import RAFormalization.PSPACE.Provenance
import RAFormalization.PSPACE.Cycle

/-! Section 4.1, converse. Cut the cyclic thread order immediately after
a rejecting DFA. Every edge of the execution graph then increases in rank. -/

namespace RA.PSPACE

variable {Alphabet A : Type} {n : Nat} {D : Fin n → DFA Alphabet}
  {es : Log n A} {rf : Rel} {zero : A} {word : List (Option Alphabet)}

/-- A fresh execution distinguishes ordinary writes from the initial store. -/
def FreshWrites (zero : A) (es : Log n A) : Prop :=
  Differentiated es ∧ ∀ (j : Nat) (e : Event (Thread n) Unit A),
    es[j]? = some e → e.kind = .write → e.value ≠ zero

private def rotate (pivot : Fin n) (j : Nat) : Nat :=
  if j ≤ pivot.val then n+j else j

private def rank (pivot : Fin n) (j : Nat) : Nat :=
  if j < 2*n then 2 * rotate pivot (j/2) + j%2 else 2*n+j

private theorem rank_first (p i : Fin n) : rank p (2*i.val) = 2 * rotate p i.val := by
  unfold rank
  rw [if_pos (by omega), show 2*i.val / 2 = i.val by omega, show 2*i.val % 2 = 0 by omega]; rfl

private theorem rank_second (p i : Fin n) : rank p (2*i.val+1) = 2 * rotate p i.val+1 := by
  unfold rank
  rw [if_pos (by omega), show (2*i.val+1)/2 = i.val by omega, show (2*i.val+1)%2 = 1 by omega]

private theorem rank_next (p i : Fin n) (ne : i ≠ p) :
    rank p (2*i.val+1) < rank p (2*(next i).val) := by
  have diff : i.val ≠ p.val := fun eq ↦ ne (Fin.ext eq)
  rw [rank_first, rank_second]
  unfold rotate next
  split <;> simp only <;> split <;> split <;> omega

private theorem rank_nil (p i : Fin n) : rank p (2*i.val+1) < rank p (2*n) := by
  rw [rank_second]
  simp [rank, rotate]
  split <;> omega

/-- Each ordinary write precedes nil or is nil. Every output follows nil. -/
private theorem rank_write_read (p : Fin n) {a b} {e f : Event (Thread n) Unit A}
    (src : Slot a e) (dst : Slot b f) (write : e.kind = .write) (read : f.kind = .read) :
    rank p a < rank p b := by
  have before : rank p a ≤ rank p (2*n) := by
    cases src with
    | first i =>
      have lt := rank_nil p i
      rw [rank_first]
      rw [rank_second] at lt
      omega
    | second i => exact Nat.le_of_lt (rank_nil p i)
    | nil => exact Nat.le_refl _
    | read => cases write
  apply Nat.lt_of_le_of_lt before
  cases dst with
  | first | second | nil => cases read
  | read i =>
    unfold rank
    rw [if_neg (by omega), if_neg (by omega)]
    omega

private theorem rank_po (p : Fin n) (layout : Layout es) {a b} (po : programOrder es a b) :
    rank p a < rank p b := by
  obtain ⟨lt, e, he, f, hf, same⟩ := po
  have src := layout a e he
  have dst := layout b f hf
  by_cases read : f.kind = .read
  · apply rank_write_read p src dst _ read
    cases src <;> cases dst <;> simp_all <;> omega
  · -- The sole program-order pair ending in a write is the local pair.
    cases src <;> cases dst <;> simp_all <;> subst_vars <;>
      first | omega | (rw [rank_first, rank_second]; omega)

private theorem rank_rf (p : Fin n) (layout : Layout es) (valid : ReadsFrom es rf)
    {a b} (edge : rf a b) : rank p a < rank p b := by
  obtain ⟨_, e, he, f, hf, we, read, _⟩ := valid.1 a b edge
  exact rank_write_read p (layout a e he) (layout b f hf) we read

private theorem rank_path {edges : Rel} {f : Nat → Nat}
    (inc : ∀ {i j}, edges i j → f i < f j) {i j} (p : Reach edges i j) : f i < f j := by
  induction p with
  | edge e => exact inc e
  | tail _ e ih => exact Nat.lt_trans ih (inc e)

/-- A source of a read on thread i is the second local write, nil, or
the successor's first write. The last case implies acceptance by DFA i. -/
private theorem source_cases (shape : OutputPrefix D zero es word) (fresh : FreshWrites zero es)
    (valid : ReadsFrom es rf) {a r} (src : rf a r) :
    ∃ i : Fin n, r = 2*n+1+i.val ∧
      (a = 2*i.val+1 ∨ a = 2*n ∨ (a = 2*(next i).val ∧ final = run (D i) word)) := by
  obtain ⟨_, e, he, f, hf, wk, rk, _, value⟩ := valid.1 _ _ src
  have identify {j} (h : Written es j f.value) : a = j := by
    obtain ⟨w, hw, write, v⟩ := h
    exact fresh.1 a j e w he hw wk write (Subsingleton.elim _ _) (value.trans v.symm)
  cases shape.layout r f hf with
  | first | second | nil => cases rk
  | read i v =>
    refine ⟨i, rfl, ?_⟩
    rcases shape.origin i v hf with initial | own | nil | ⟨token, accepts⟩
    · exact False.elim (fresh.2 a e he wk (value.trans initial))
    · exact .inl (identify own)
    · exact .inr (.inl (identify nil))
    · exact .inr (.inr ⟨identify token, accepts⟩)

private theorem local_predecessor (layout : Layout es) {i : Fin n} {b r}
    (order : programOrder es b r) (idx : r = 2*n+1+i.val) :
    b = 2*i.val ∨ b = 2*i.val+1 := by
  obtain ⟨lt, e, he, f, hf, same⟩ := order
  cases layout r f hf with
  | first | second | nil => omega
  | read j v =>
    have eq : j = i := Fin.ext (by omega)
    subst j
    cases layout b e he <;> simp at same <;> subst_vars <;> omega

/-- The final edge into an output is either its unique source edge
or a local program-order edge. In either case, a distinct write reaching
the read has smaller rank than the source. -/
private theorem rank_co (shape : OutputPrefix D zero es word) (fresh : FreshWrites zero es)
    (valid : ReadsFrom es rf) (p : Fin n) (reject : run (D p) word ≠ final)
    {b a} (co : (traceGraph es rf).co () b a) : rank p b < rank p a := by
  obtain ⟨_, _, ne, r, path, src⟩ := (traceGraph_co_iff valid).mp co
  obtain ⟨i, idx, alternatives⟩ := source_cases shape fresh valid src
  have inc {u v} (edge : join (programOrder es) rf u v) : rank p u < rank p v :=
    edge.elim (rank_po p shape.layout) (rank_rf p shape.layout valid)
  have last {j} (edge : join (programOrder es) rf j r) :
      j = a ∨ rank p j < rank p a := by
    rcases edge with po | read
    · have pair : rank p (2*i.val) < rank p (2*i.val+1) := by rw [rank_first, rank_second]; omega
      have localEdge := local_predecessor shape.layout po idx
      rcases alternatives with own | nil | ⟨nextSource, accepts⟩
      · rcases localEdge with first | second
        · exact .inr (by rw [first, own]; exact pair)
        · exact .inl (second.trans own.symm)
      · have toNil := rank_nil p i
        right
        rw [nil]
        rcases localEdge with rfl | rfl <;> omega
      · have other : i ≠ p := by rintro rfl; exact reject accepts.symm
        have toNext := rank_next p i other
        right
        rw [nextSource]
        rcases localEdge with rfl | rfl <;> omega
    · obtain ⟨_, _, _, e, he, _, readKind, _⟩ := valid.1 _ _ src
      obtain ⟨_, _, unique⟩ := valid.2 _ e he readKind
      exact .inl ((unique _ read).trans (unique _ src).symm)
  cases path with
  | edge e => exact (last e).resolve_left ne
  | tail earlier e =>
    have lt := rank_path (edges := join (programOrder es) rf) (f := rank p) inc earlier
    rcases last e with eq | later
    · rwa [eq] at lt
    · exact Nat.lt_trans lt later

private theorem ordered_output (shape : OutputPrefix D zero es word)
    (fresh : FreshWrites zero es) (valid : ReadsFrom es rf)
    (p : Fin n) (reject : run (D p) word ≠ final) : (traceGraph es rf).RA := by
  rintro ⟨⟩ i cycle
  have increases : rank p i < rank p i := by
    refine rank_path (edges := join (join (programOrder es) rf) ((traceGraph es rf).co ()))
      (f := rank p) ?_ cycle
    rintro a b ((po | read) | co)
    · exact rank_po p shape.layout po
    · exact rank_rf p shape.layout valid read
    · exact rank_co shape fresh valid p reject co
  exact Nat.lt_irrefl _ increases

private theorem writes_only {es : Log n A} (writes : ∀ e ∈ es, e.kind = .write)
    (valid : ReadsFrom es rf) : (traceGraph es rf).RA := by
  have noRead {i j} (src : rf i j) : False := by
    obtain ⟨_, _, _, r, hr, _, read, _⟩ := valid.1 _ _ src
    exact Kind.noConfusion (read.symm.trans (writes r (List.mem_of_getElem? hr)))
  intro x
  apply Forward.acyclic
  rintro i j (edge | co)
  · exact traceGraph_forward valid _ _ edge
  · obtain ⟨_, _, _, _, _, src⟩ := (traceGraph_co_iff valid).mp co
    exact False.elim (noRead src)

/-- A cycle in any fresh initialized run with a reads-from graph yields
one word accepted by all the original DFAs. -/
theorem cycle_implies_commonWord (D : Fin n → DFA Alphabet) (nonempty : 0 < n)
    (zero : A) {q xs} (path : Path (dfarm D) (dfarm D).initial xs q)
    (fresh : FreshWrites zero (events (fun _ ↦ zero) xs))
    (valid : ReadsFrom (events (fun _ ↦ zero) xs) rf)
    (cycle : ¬ (traceGraph (events (fun _ ↦ zero) xs) rf).RA) :
    ∃ word, ∀ i, (D i).Accepts word := by
  rcases classify_run zero path with writes | ⟨w, shape⟩
  · exact False.elim (cycle (writes_only writes valid))
  · apply (normalized_intersection D nonempty).mp
    exact ⟨w, fun i ↦ Classical.byContradiction fun reject ↦
      cycle (ordered_output shape fresh valid i reject)⟩

end RA.PSPACE
