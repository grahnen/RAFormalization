import RAFormalization.PSPACE.Output

/-! Section 4.1. Classify the possible sources of every output in an arbitrary run. -/

namespace RA.PSPACE

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}

abbrev Log (n : Nat) (A : Type) := List (Event (Thread n) Unit A)

/-- The value of the ordinary write at position j. -/
def Written (es : Log n A) (j : Nat) (v : A) : Prop :=
  ∃ e, es[j]? = some e ∧ e.kind = .write ∧ e.value = v

theorem Written.append {es : Log n A} {j v} (h : Written es j v) (tail : Log n A) :
    Written (es ++ tail) j v := by
  obtain ⟨e, atE, rest⟩ := h
  exact ⟨e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atE).1]; exact atE, rest⟩

/-- Only the first write of the next thread depends on the simulated state. -/
def Origin (zero : A) (es : Log n A) (i : Fin n) (atState : Prop) (v : A) : Prop :=
  v = zero ∨ Written es (2*i.val+1) v ∨ Written es (2*n) v ∨
    Written es (2*(next i).val) v ∧ atState

theorem Origin.extend {zero : A} {es : Log n A} {i : Fin n} {P Q : Prop} {v : A}
    (h : Origin zero es i P v) (tail : Log n A) (step : P → Q) :
    Origin zero (es ++ tail) i Q v := by
  rcases h with initial | own | nil | ⟨token, state⟩
  · exact .inl initial
  · exact .inr (.inl (own.append tail))
  · exact .inr (.inr (.inl (nil.append tail)))
  · exact .inr (.inr (.inr ⟨token.append tail, step state⟩))

/-- Figures 13 and 14, with zero-based positions. -/
inductive Slot : Nat → Event (Thread n) Unit A → Prop where
  | first (i : Fin n) (v : A) : Slot (2*i.val) ⟨.write, some i, (), v⟩
  | second (i : Fin n) (v : A) : Slot (2*i.val+1) ⟨.write, some i, (), v⟩
  | nil (v : A) : Slot (2*n) (⟨.write, none, (), v⟩ : Event (Thread n) Unit A)
  | read (i : Fin n) (v : A) : Slot (2*n+1+i.val) ⟨.read, some i, (), v⟩

def Layout (es : Log n A) : Prop := ∀ j e, es[j]? = some e → Slot j e

private theorem Layout.snoc {es : Log n A} {e} (layout : Layout es) (slot : Slot es.length e) :
    Layout (es ++ [e]) := by
  intro j f hf
  by_cases before : j < es.length
  · rw [List.getElem?_append_left before] at hf
    exact layout _ _ hf
  · have bound := (List.getElem?_eq_some_iff.mp hf).1
    simp at bound
    have eq : j = es.length := by omega
    rw [eq, List.getElem?_concat_length] at hf
    cases hf
    exact eq.symm ▸ slot

def Marked (D : Fin n → DFA Alphabet) (zero : A) (es : Log n A)
    (words : Fin n → List (Option Alphabet)) (mem : Store D A) : Prop :=
  ∀ i q, Origin zero es i (q = run (D i) (words i)) (mem (.dfa i q))

private structure Init (D : Fin n → DFA Alphabet) (zero : A) (k : Nat)
    (mem : Store D A) (es : Log n A) : Prop where
  bound : k ≤ n
  length : es.length = 2*k
  layout : Layout es
  marked : Marked D zero es (fun _ ↦ []) mem

private structure Stage (D : Fin n → DFA Alphabet) (zero : A)
    (words : Fin n → List (Option Alphabet)) (k : Nat) (mem : Store D A) (es : Log n A) : Prop where
  length : es.length = 2*n+1+k
  layout : Layout es
  marked : Marked D zero es words mem
  nil : Written es (2*n) (mem .nul)
  reads : ∀ i : Fin n, i.val < k → es[2*n+1+i.val]? = some (outputEvent mem i)

private def PhaseInvariant (D : Fin n → DFA Alphabet) (zero : A)
    (phase : Phase Alphabet) (mem : Store D A) (es : Log n A) : Prop :=
  match phase with
  | .init k => Init D zero k mem es
  | .afterInit => Stage D zero (fun _ ↦ []) 0 mem es
  | .main => ∃ w, Stage D zero (fun _ ↦ w) 0 mem es
  | .letter a => ∃ w, Stage D zero (roundWord w a 0) 0 mem es
  | .shift a k => ∃ w, Stage D zero (roundWord w a k) 0 mem es
  | .output k => ∃ w, Stage D zero (fun _ ↦ w) k mem es

private theorem init_step {zero : A} {mem : Store D A} {es : Log n A} {i : Fin n}
    (h : Init D zero i.val mem es) (xs : List (In D A))
    (ops : xs.map Prod.fst = (program D).ops (.init i)) :
    Init D zero (i.val+1) (replay mem xs) (es ++ events mem xs) := by
  obtain ⟨⟨op, u⟩, tail, rfl, first, second⟩ := List.map_eq_cons_iff.mp ops
  simp only at first second
  subst op
  obtain ⟨v, rfl, _⟩ := replay_single second mem
  let a : Event (Thread n) Unit A := ⟨.write, some i, (), u⟩
  let b : Event (Thread n) Unit A := ⟨.write, some i, (), v⟩
  have firstSlot : Slot es.length a := h.length.symm ▸ Slot.first i u
  have secondSlot : Slot (es ++ [a]).length b := by simp [h.length]; exact .second i v
  have log : Layout (es ++ [a,b]) := by
    simpa using (h.layout.snoc firstSlot).snoc secondSlot
  refine ⟨i.isLt, ?_, log, ?_⟩
  · simp [events, h.length]; omega
  intro j q
  change Origin zero (es ++ [a,b]) j (q = start (D j))
    (update (update mem (.dfa (previous i) (start (D (previous i)))) u) (.dfa i final) v (.dfa j q))
  simp only [update, eq_start_reg, eq_final_reg]
  split
  · rename_i same
    obtain ⟨rfl, _⟩ := same
    exact .inr (.inl ⟨b, by rw [List.getElem?_append_right (by rw [h.length]; omega)]; simp [h.length], rfl, rfl⟩)
  · split
    · rename_i same
      obtain ⟨index, state⟩ := same
      exact .inr (.inr (.inr ⟨⟨a, by rw [index, ← h.length]; simp, rfl, rfl⟩, state⟩))
    · exact (h.marked j q).extend _ id

private theorem shift_step {zero : A} {mem : Store D A} {es : Log n A}
    {w : List (Option Alphabet)} {a : Option Alphabet} {i : Fin n} {q : DState (D i)}
    (h : Stage D zero (roundWord w a i.val) 0 mem es) (xs : List (In D A))
    (ops : xs.map Prod.fst = (program D).ops (.shift a i q)) :
    Stage D zero (roundWord w a (i.val+1)) 0 (replay mem xs) (es ++ events mem xs) := by
  obtain ⟨silent, nil, localStore, others⟩ := shift_effect mem a i q xs ops
  rw [silent, List.append_nil]
  refine ⟨h.length, h.layout, ?_, by rw [nil]; exact h.nil, by simp⟩
  intro j p
  by_cases same : j = i
  · subst j
    rw [localStore]
    split
    · rename_i destination
      have old := h.marked i q
      simp only [Origin, roundWord, Nat.lt_irrefl, ↓reduceIte] at old
      rw [nextState]
      exact old.imp id (fun rest ↦ rest.imp id fun cases ↦
        cases.imp id fun pair ↦ ⟨pair.1, by rw [destination, pair.2]⟩)
    · exact .inr (.inr (.inl h.nil))
  · rw [others j same, roundWord_same w a same]
    exact h.marked j p

private theorem output_step {zero : A} {mem : Store D A} {es : Log n A}
    {w : List (Option Alphabet)} {i : Fin n}
    (h : Stage D zero (fun _ ↦ w) i.val mem es) :
    Stage D zero (fun _ ↦ w) (i.val+1) mem (es ++ [outputEvent mem i]) := by
  refine ⟨by simp [h.length, Nat.add_assoc], h.layout.snoc ?_,
    fun j q ↦ (h.marked j q).extend _ id, h.nil.append _, ?_⟩
  · rw [h.length]; exact .read i _
  · intro j hj
    by_cases lt : j.val < i.val
    · rw [List.getElem?_append_left (by rw [h.length]; omega)]
      exact h.reads j lt
    · have same : j = i := Fin.ext (by omega)
      rw [same, ← h.length, List.getElem?_concat_length]

private theorem phase_step (zero : A) (b : Block D) (mem : Store D A) (es : Log n A)
    (xs : List (In D A)) (h : PhaseInvariant D zero ((program D).source b) mem es)
    (ops : xs.map Prod.fst = (program D).ops b) :
    PhaseInvariant D zero ((program D).target b) (replay mem xs) (es ++ events mem xs) := by
  cases b with
  | init i => exact init_step h xs ops
  | writeNil =>
    change Init D zero n mem es at h
    obtain ⟨v, rfl, _⟩ := replay_single ops mem
    let e : Event (Thread n) Unit A := ⟨.write, none, (), v⟩
    change Stage D zero (fun _ ↦ []) 0 (update mem .nul v) (es ++ [e])
    refine ⟨by simp [h.length], h.layout.snoc ?_, ?_, ?_, by simp⟩
    · rw [h.length]; exact .nil v
    · intro i q
      simp only [update, reduceCtorEq, ↓reduceIte]
      exact (h.marked i q).extend _ id
    · exact ⟨e, by rw [← h.length, List.getElem?_concat_length], rfl, by simp [update, e]⟩
  | shift a i q =>
    obtain ⟨w, stage⟩ := h
    exact ⟨w, shift_step stage xs ops⟩
  | output i =>
    obtain ⟨w, stage⟩ := h
    obtain ⟨v, rfl, _⟩ := replay_single ops mem
    exact ⟨w, output_step stage⟩
  | begin =>
    rw [epsilon_store mem ops, epsilon_events mem ops, List.append_nil]
    exact ⟨[], h⟩
  | choose a =>
    rw [epsilon_store mem ops, epsilon_events mem ops, List.append_nil]
    obtain ⟨w, stage⟩ := h
    have eq : roundWord (n := n) w a 0 = fun _ ↦ w := by funext i; simp [roundWord]
    exact ⟨w, by rw [eq]; exact stage⟩
  | firstDFA | beginOutput =>
    rw [epsilon_store mem ops, epsilon_events mem ops, List.append_nil]
    exact h
  | finish a =>
    rw [epsilon_store mem ops, epsilon_events mem ops, List.append_nil]
    obtain ⟨w, stage⟩ := h
    have eq : roundWord (n := n) w a n = fun _ ↦ w ++ [a] := by
      funext i
      simp [roundWord, i.isLt]
    exact ⟨w ++ [a], by rw [← eq]; exact stage⟩

/-- A prefix that reaches output has one common word for all reads so far. -/
structure OutputPrefix (D : Fin n → DFA Alphabet) (zero : A) (es : Log n A)
    (word : List (Option Alphabet)) : Prop where
  layout : Layout es
  origin : ∀ i : Fin n, ∀ v, es[2*n+1+i.val]? = some ⟨.read, some i, (), v⟩ →
    Origin zero es i (final = run (D i) word) v

private def Classified (D : Fin n → DFA Alphabet) (zero : A) (es : Log n A) : Prop :=
  (∀ e ∈ es, e.kind = .write) ∨ ∃ w, OutputPrefix D zero es w

private theorem before_output {es : Log n A} (layout : Layout es)
    (bound : es.length ≤ 2*n+1) : ∀ e ∈ es, e.kind = .write := by
  intro e member
  obtain ⟨j, atE⟩ := List.mem_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp atE).1
  cases layout j e atE with
  | first | second | nil => rfl
  | read => omega

private theorem at_boundary {zero : A} {mem : Store D A} {es : Log n A}
    {phase} (h : PhaseInvariant D zero phase mem es) :
    Classified D zero es := by
  cases phase with
  | init k =>
    have bound := h.bound
    exact .inl (before_output h.layout (by rw [h.length]; omega))
  | afterInit => exact .inl (before_output h.layout (by simp [h.length]))
  | main | letter | shift =>
    obtain ⟨_, stage⟩ := h
    exact .inl (before_output stage.layout (by simp [stage.length]))
  | output k =>
    obtain ⟨w, stage⟩ := h
    refine .inr ⟨w, stage.layout, ?_⟩
    intro i v read
    have lt := (List.getElem?_eq_some_iff.mp read).1
    rw [stage.length] at lt
    rw [stage.reads i (by omega)] at read
    cases read
    exact stage.marked i final

private theorem nothing_read (mem : Store D A) (xs : List (In D A))
    (none : ∀ t x r, Op.read t x r ∉ xs.map Prod.fst) :
    ∀ e ∈ events mem xs, e.kind = .write := by
  induction xs generalizing mem with
  | nil => simp [events]
  | cons step tail ih =>
    rcases step with ⟨op, v⟩
    have rest := ih (execute mem (op,v)) (fun t x r h ↦ none t x r (List.mem_cons_of_mem _ h))
    cases op with
    | write =>
      intro e h
      rcases List.mem_cons.mp h with rfl | later
      · rfl
      · exact rest _ later
    | copy => exact rest
    | read => exact False.elim (none _ _ _ List.mem_cons_self)

/-- An unfinished block contributes only writes or silent steps.
The output blocks consist of a single read. -/
theorem classify_run (zero : A) {q xs} (path : Path (dfarm D) (dfarm D).initial xs q) :
    (∀ e ∈ events (fun _ ↦ zero) xs, e.kind = .write) ∨
    ∃ w, OutputPrefix D zero (events (fun _ ↦ zero) xs) w := by
  have initial : PhaseInvariant D zero (.init 0) (fun _ ↦ zero) [] :=
    ⟨Nat.zero_le _, rfl, by simp [Layout], fun _ _ ↦ .inl rfl⟩
  have h := (program D).path_invariant _ (phase_step zero) path (fun _ ↦ zero) [] initial
  rw [List.nil_append] at h
  change Classified D zero _
  cases q with
  | ready phase => exact at_boundary h
  | inside b k =>
    obtain ⟨mem, es, steps, entry, ops, _, eq⟩ := h
    rw [eq]
    by_cases full : ((program D).ops b).length ≤ k
    · rw [List.take_of_length_le full] at ops
      exact at_boundary (phase_step zero b mem es steps entry ops)
    by_cases empty : k = 0
    · rw [empty, List.take_zero] at ops
      rw [List.map_eq_nil_iff.mp ops, events, List.append_nil]
      exact at_boundary entry
    have pre : ∀ e ∈ es, e.kind = .write := by
      cases b with
      | output => simp [program] at full; omega
      | init | writeNil => exact before_output entry.layout (by have := entry.bound; rw [entry.length]; omega)
      | begin => exact before_output entry.layout (by simp [entry.length])
      | choose | firstDFA | shift | finish | beginOutput =>
        obtain ⟨_, stage⟩ := entry
        exact before_output stage.layout (by simp [stage.length])
    have noRead : ∀ t x r, Op.read t x r ∉ steps.map Prod.fst := by
      intro t x r
      rw [ops]
      intro found
      have mem := List.mem_of_mem_take found
      cases b with
      | output => simp [program] at full; omega
      | shift =>
        simp only [program, List.mem_cons, List.mem_append] at mem
        rcases mem with impossible | clear | last
        · cases impossible
        · obtain ⟨_, _, eq⟩ := List.mem_map.mp clear
          cases eq
        · simp at last
      | _ => simp [program] at mem
    exact .inl fun e member ↦ (List.mem_append.mp member).elim (pre e) (nothing_read mem steps noRead e)

end RA.PSPACE
