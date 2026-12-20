"""Compare Figure 11 variants with WRA on every preprocessed trace in a finite alphabet."""
from collections import deque
from functools import cache
from itertools import product

V, H, L = range(3)
BAD = object()


def event_step(rows, op):
    """One row per register's current write w. Columns are register writes
    and last events of threads. Bits mean w reaches the column (inclusive),
    or reaches it through a strictly later write on w's variable.
    """
    k, t, x, b = op
    dest = 1 << b
    src = 1 << t  # thread column, or source register for a copy
    if k == "C" and t == b:
        return rows
    if k == "R":
        if not rows[b] or rows[b][0] != x:
            return None  # ghost or variable mismatch
        if rows[b][2] & src:
            return BAD
    out = []
    for i, row in enumerate(rows):
        if i == b and k == "W":
            out.append((x, src | dest, 0))
            continue
        if i == b and k == "C":
            row = rows[t]
        if not row:
            out.append(None)
            continue
        y, reaches, crossed = row
        if k == "R":
            if reaches & dest:
                reaches |= src
            if crossed & dest:
                crossed |= src
        else:
            reaches &= ~dest
            crossed &= ~dest
            if reaches & src:
                reaches |= dest
                if k == "W" and x == y:
                    crossed |= src
            if crossed & src:
                crossed |= dest
        out.append((y, reaches, crossed))
    return tuple(out)


# "earlier" denotes the three-status system from WRA-rule-changes.md.
# "two" denotes the audit proposal. Other modes isolate individual changes.
def transfers(op, fact, mode):
    """Backward rule instances. Cursor numbers below nr denote registers."""
    k, t, y, b = op
    phase, a, c, x = fact
    revised = mode.startswith("earlier")
    if k == "C":
        # b := t
        if b == t and mode == "no_self":
            return
        u = t if a == b else a
        v = t if c == b else c
        if revised and phase != L and a != c and u == v:
            return
        if phase == L and mode == "earlier_drop_link_merge" and a != c and u == v:
            return
        if mode == "no_equal_copy" and a == c:
            return
        yield phase, u, v, x
    elif k == "W":
        if ((a != b or mode == "skip_target") and (c != b or mode == "skip_cursor")
                and (a != c or mode != "no_equal_write")
                and not (phase == L and mode == "earlier_no_link_write")):
            yield fact
        if a != b and c == b and x != y and phase != L:
            yield phase, a, t, x  # 3
        resolve_link = mode not in ("earlier_no_link4", "earlier_neither")
        if a != b and c in (b, t) and x == y and (phase != L or resolve_link):
            yield H, a, t, x  # 4
    else:
        if (a != c or mode != "no_equal_read") and not (
                phase == L and mode == "earlier_no_link_read"):
            yield fact
        if c != t or phase == L:
            return
        if x != y and a != b:
            yield phase, a, b, x  # 2
        if x == y and a != b:
            if revised or mode in ("printed56", "only6"):
                if phase != H or mode not in ("earlier_no_hidden5", "earlier_neither"):
                    yield H, a, b, x  # printed 5
            elif mode != "no5":
                yield phase, a, b, x  # preserve status
            if phase == H:
                if mode in ("printed56", "only5"):
                    yield H, a, a, x  # 6b
                if revised and mode != "earlier_no_link":
                    yield L, a, b, x
        if x == y and a == b and phase == H and mode != "no6a":
            yield H, a, a, x  # 6a


def checker(nr, nt, nx, mode, copies=True):
    """BFS over pairs of graph summaries and sets of active rule facts.

    Return (number of states, transitions) on agreement, or the first
    disagreement and a shortest witness. Both failure verdicts are absorbing.
    """
    regs = range(nr)
    threads = range(nr, nr + nt)
    ops = list(product("WR", threads, range(nx), regs))
    if copies:
        ops.extend(product("C", regs, [0], regs))
    facts = list(product(range(3), regs, range(nr + nt), range(nx)))
    index = {f: i for i, f in enumerate(facts)}
    # Reverse the direction of each rule to scan forward from any possible
    # failure write (7) toward a matching seed read (1).
    rules = {}
    for op in ops:
        k, t, x, a = op
        seed = (1 << index[V, a, t, x]) if k == "R" else 0
        start = 0
        if k == "W":
            start = (1 << index[H, a, t, x]) | (1 << index[H, a, a, x])
            if mode.startswith("earlier") and mode != "earlier_no_link7":
                start |= 1 << index[L, a, a, x]
        edges = [0] * len(facts)
        for j, later in enumerate(facts):
            for earlier in transfers(op, later, mode):
                edges[index[earlier]] |= 1 << j
        rules[op] = seed, start, edges

    @cache
    def advance(active, op):
        seed, result, edges = rules[op]
        if active & seed:
            return BAD
        while active:
            i = active & -active
            active ^= i
            result |= edges[i.bit_length() - 1]
        return result

    root = (None,) * nr, 0
    todo = deque([root])
    previous = {root: None}
    tested = 0
    while todo:
        state = todo.popleft()
        rows, active = state
        for op in ops:
            nxt = event_step(rows, op)
            if nxt is None:
                continue
            tested += 1
            derived = advance(active, op)
            if (nxt is BAD) != (derived is BAD):
                trace = [op]
                while previous[state]:
                    state, op = previous[state]
                    trace.append(op)
                return "miss" if nxt is BAD else "false alarm", list(reversed(trace))
            if nxt is not BAD and (nxt, derived) not in previous:
                previous[nxt, derived] = state, op
                todo.append((nxt, derived))
    return len(previous), tested


def show(op, nr):
    k, t, x, b = op
    if k == "C":
        return f"{chr(97+b)}:={chr(97+t)}"
    return f"{k}_{chr(65+t-nr)}({chr(120+x)},{chr(97+b)})"


if __name__ == "__main__":
    # Keep the transparency rules and self-copies semantically correct
    # unless a mode explicitly tests removing those conditions.
    for mode in ("two", "earlier", "earlier_no_link4", "earlier_no_hidden5", "only6"):
        copies = mode != "only6"
        result = checker(3, 2, 2, mode, copies)
        print(mode, "with copies" if copies else "without copies", result)
        assert isinstance(result[0], int)
    for mode in (
        "only6", "only5", "no5", "no6a", "skip_target", "skip_cursor",
        "no_equal_read", "no_equal_write", "no_equal_copy", "no_self",
        "earlier_no_link", "earlier_no_link7", "earlier_drop_link_merge",
        "earlier_no_link_read", "earlier_no_link_write", "earlier_neither",
    ):
        verdict, trace = checker(2, 3, 2, mode)
        assert isinstance(verdict, str)
        print(mode, verdict, "  ".join(show(op, 2) for op in trace))
