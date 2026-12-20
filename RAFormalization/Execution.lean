import RAFormalization.Trace

/-! Figures 6 and 7. Build the three edge relations one event at a time
and identify them with the relations used in the consistency tests. -/

namespace RA

variable {Q T X R A : Type}

/-- The states of Definition 1 are the initial state and the transition endpoints. -/
def Machine.state (M : Machine Q T X R) (q : Q) : Prop :=
  q = M.initial ∨ ∃ u op v, M.edge u op v ∧ (q = u ∨ q = v)

theorem Machine.states_finite_reachable (M : Machine Q T X R) (wf : M.WellFormed) :
    (∃ states : List Q, ∀ q, M.state q ↔ q ∈ states) ∧
    ∀ q, M.state q → ∃ xs : List (Input T X R Unit), Path M M.initial xs q := by
  obtain ⟨_, ⟨edges, labels⟩, reach⟩ := wf
  constructor
  · refine ⟨M.initial :: edges.flatMap (fun e ↦ [e.1, e.2.2]), fun q ↦ ?_⟩
    simp only [Machine.state, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
    apply or_congr_right
    constructor
    · rintro ⟨u, op, v, edge, endpoint⟩
      exact ⟨(u,op,v), (labels _ _ _).mp edge, endpoint⟩
    · rintro ⟨⟨u,op,v⟩, mem, endpoint⟩
      exact ⟨u, op, v, (labels _ _ _).mpr mem, endpoint⟩
  · rintro q (rfl | ⟨u, op, v, edge, rfl | rfl⟩)
    · exact ⟨[], .nil _⟩
    · exact reach _ _ _ edge
    · obtain ⟨xs, path⟩ := reach _ _ _ edge
      exact ⟨xs ++ [(op, ())], path.append (.cons edge (.nil _))⟩

namespace Execution

/-- Initial writes are present at every cut. The numbered events are the
ordinary observations. Only numbered events can be endpoints of edges
under the no-initial-read convention of Section 2.3.1. -/
inductive Vertex (X : Type) where
  | initial (variableName : X)
  | observed (index : Nat)

def label (zero : A) (es : List (Event T X A)) : Vertex X → Option (Event (Option T) X A)
  | .initial x => some ⟨.write, none, x, zero⟩
  | .observed i => es[i]?.map fun e ↦ ⟨e.kind, some e.thread, e.var, e.value⟩

/-- Extend a relation by all its incoming edges to the new event. -/
private def incoming (old edges : Rel) (r : Nat) : Rel :=
  fun i j ↦ old i j ∨ j = r ∧ edges i r

/-- Each prefix uses the source choices of the same run. A write has
no incoming reads-from edge, so its coherence update is empty. -/
def build (es : List (Event T X A)) (rf : Rel) : Nat → Graph X
  | 0 => ⟨fun _ _ ↦ False, fun _ _ ↦ False, fun _ _ _ ↦ False⟩
  | r+1 =>
    let old := build es rf r
    let po' := incoming old.po (programOrder es) r
    let rf' := incoming old.rf rf r
    ⟨po', rf', fun x b a ↦ old.co x b a ∨
      writeOn es x b ∧ writeOn es x a ∧ b ≠ a ∧ b < r ∧ a < r ∧
        rf' a r ∧ Reach (join po' rf') b r⟩

private theorem incoming_eq {edges : Rel} (h : Forward edges) (r : Nat) :
    incoming (restrict r edges) edges r = restrict (r+1) edges := by
  funext i j
  apply propext
  constructor
  · rintro (⟨e, _, _⟩ | ⟨rfl, e⟩) <;> have := h _ _ e <;> exact ⟨e, by omega, by omega⟩
  · rintro ⟨e, _, bound⟩
    have := h _ _ e
    by_cases last : j = r
    · exact .inr ⟨last, last ▸ e⟩
    · exact .inl ⟨e, by omega, by omega⟩

private theorem restrict_join (p s : Rel) (k : Nat) :
    join (restrict k p) (restrict k s) = restrict k (join p s) := by
  funext i j
  simp only [join, restrict, or_and_right]

private theorem prefix_edges {es : List (Event T X A)} {rf : Rel}
    (valid : ReadsFrom es rf) (n : Nat) :
    (build es rf n).po = restrict n (programOrder es) ∧
    (build es rf n).rf = restrict n rf ∧
    ∀ x b a, (build es rf n).co x b a ↔
      writeOn es x b ∧ writeOn es x a ∧ b ≠ a ∧
      ∃ r, r < n ∧ b < r ∧ a < r ∧ rf a r ∧
        Reach (restrict (r+1) (join (programOrder es) rf)) b r := by
  have poF : Forward (programOrder es) := fun _ _ edge ↦ edge.1
  have rfF : Forward rf := fun _ _ edge ↦ (valid.1 _ _ edge).1
  induction n with
  | zero => simp [build, restrict, funext_iff]
  | succ n ih =>
    simp only [build, ih.1, ih.2.1, incoming_eq poF, incoming_eq rfF, restrict_join,
      true_and]
    intro x b a
    rw [ih.2.2]
    constructor
    · rintro (⟨wb, wa, ne, r, bound, rest⟩ | ⟨wb, wa, ne, bn, an, src, path⟩)
      · exact ⟨wb, wa, ne, r, by omega, rest⟩
      · exact ⟨wb, wa, ne, n, by omega, bn, an, src.1, path⟩
    · rintro ⟨wb, wa, ne, r, bound, br, ar, src, path⟩
      by_cases last : r = n
      · subst r
        exact .inr ⟨wb, wa, ne, br, ar, ⟨src, by omega, by omega⟩, path⟩
      · exact .inl ⟨wb, wa, ne, r, by omega, br, ar, src, path⟩

/-- On a complete run the incremental updates give exactly traceGraph. -/
theorem build_eq_traceGraph {es : List (Event T X A)} {rf : Rel} (valid : ReadsFrom es rf) :
    build es rf es.length = traceGraph es rf := by
  obtain ⟨po, reads, co⟩ := prefix_edges valid es.length
  have rfBound {i j} (edge : rf i j) : j < es.length := by
    obtain ⟨_, _, _, _, hr, _⟩ := valid.1 _ _ edge
    exact (List.getElem?_eq_some_iff.mp hr).1
  have p : (build es rf es.length).po = programOrder es := by
    rw [po]
    funext i j
    apply propext
    refine ⟨And.left, fun edge ↦ ?_⟩
    obtain ⟨_, _, hi, _, hj, _⟩ := (show programOrder es i j from edge)
    exact ⟨edge, (List.getElem?_eq_some_iff.mp hi).1, (List.getElem?_eq_some_iff.mp hj).1⟩
  have r : (build es rf es.length).rf = rf := by
    rw [reads]
    funext i j
    exact propext ⟨And.left, fun e ↦ ⟨e, Nat.lt_trans (valid.1 _ _ e).1 (rfBound e), rfBound e⟩⟩
  have c : (build es rf es.length).co = (traceGraph es rf).co := by
    funext x b a
    apply propext
    rw [co]
    constructor
    · rintro ⟨wb, wa, ne, j, _, rest⟩
      exact ⟨wb, wa, ne, j, rest⟩
    · rintro ⟨wb, wa, ne, j, bj, aj, src, path⟩
      exact ⟨wb, wa, ne, j, rfBound src, bj, aj, src, path⟩
  change Graph.mk (build es rf es.length).po (build es rf es.length).rf (build es rf es.length).co = _
  rw [p, r, c]
  rfl

end Execution
end RA
