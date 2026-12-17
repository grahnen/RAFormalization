import RAFormalization.PSPACE.DFAReduction
import RAFormalization.RevisedWra

namespace RA.PSPACE.Repaired

inductive Source where
  | nul | own | next
  deriving DecidableEq

abbrev RingThread := Option Nat

def next (n i : Nat) : Nat := if i + 1 < n then i + 1 else 0

theorem next_lt (hi : i < n) : next n i < n := by
  unfold next
  split <;> omega

def first (i : Nat) : Nat := 2*i+1
def second (i : Nat) : Nat := 2*i+2
def out (n i : Nat) : Nat := first n + i

def sourceIndex (n i : Nat) : Source → Nat
  | .nul => 0
  | .own => second i
  | .next => first (next n i)

def writeEvent (v : Nat → A) (j : Nat) : Event RingThread Unit A :=
  ⟨.write, if j = 0 then none else some ((j-1)/2), (), v j⟩

def writes (v : Nat → A) (n : Nat) : List (Event RingThread Unit A) :=
  List.ofFn fun j : Fin (first n) ↦ writeEvent v j

def readEvent (v : Nat → A) (n : Nat) (s : Nat → Source) (i : Nat) : Event RingThread Unit A :=
  ⟨.read, some i, (), v (sourceIndex n i (s i))⟩

def outputs (v : Nat → A) (n : Nat) (s : Nat → Source) (k : Nat) : List (Event RingThread Unit A) :=
  List.ofFn fun i : Fin k ↦ readEvent v n s i

def ringEvents (v : Nat → A) (n : Nat) (s : Nat → Source) (k : Nat) : List (Event RingThread Unit A) :=
  writes v n ++ outputs v n s k

@[simp] theorem writes_length (v : Nat → A) (n : Nat) : (writes v n).length = first n := by
  simp only [writes, List.length_ofFn]

@[simp] theorem outputs_length (v : Nat → A) (n : Nat) (s : Nat → Source) (k : Nat) :
    (outputs v n s k).length = k := by simp [outputs]

theorem writeEvent_first (v : Nat → A) (i : Nat) :
    writeEvent v (first i) = ⟨.write, some i, (), v (first i)⟩ := by
  simp [writeEvent, first]

theorem writeEvent_second (v : Nat → A) (i : Nat) :
    writeEvent v (second i) = ⟨.write, some i, (), v (second i)⟩ := by
  simp [writeEvent, second]; omega

theorem writes_next (v : Nat → A) (i : Nat) :
    writes v (i+1) = writes v i ++ [writeEvent v (first i), writeEvent v (second i)] := by
  unfold writes
  rw [show first (i+1) = first i + 2 by simp [first]; omega]
  simp only [List.ofFn_succ_last, Fin.coe_castSucc, Fin.val_last, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

private theorem atWrite (v : Nat → A) (n k : Nat) (s : Nat → Source) (hi : i < first n) :
    (ringEvents v n s k)[i]? = some (writeEvent v i) := by
  rw [ringEvents, List.getElem?_append_left (by simpa using hi)]
  simp only [writes, List.getElem?_ofFn, hi, dif_pos]

private theorem atRead (v : Nat → A) (n k : Nat) (s : Nat → Source) (hi : i < k) :
    (ringEvents v n s k)[out n i]? = some (readEvent v n s i) := by
  rw [ringEvents, List.getElem?_append_right (by simp [out]), writes_length]
  simp [out, outputs, hi]

private inductive View (v : Nat → A) (n k : Nat) (s : Nat → Source) :
    Nat → Event RingThread Unit A → Prop where
  | nul : View v n k s 0 (writeEvent v 0)
  | first (hi : i < n) : View v n k s (first i) (⟨.write, some i, (), v (first i)⟩ : Event RingThread Unit A)
  | second (hi : i < n) : View v n k s (second i) (⟨.write, some i, (), v (second i)⟩ : Event RingThread Unit A)
  | read (hi : i < k) : View v n k s (out n i) (readEvent v n s i)

private theorem view (h : (ringEvents v n s k)[j]? = some e) : View v n k s j e := by
  by_cases hw : j < first n
  · by_cases hz : j = 0
    · subst j
      rw [atWrite v n k s hw] at h
      cases h
      exact .nul
    have jclass : j = first ((j-1)/2) ∨ j = second ((j-1)/2) := by
      unfold first second
      omega
    have hi : (j-1)/2 < n := by unfold first at hw; omega
    rw [atWrite v n k s hw] at h
    cases h
    rcases jclass with eq | eq
    · exact eq ▸ (writeEvent_first v ((j-1)/2)).symm ▸ View.first hi
    · exact eq ▸ (writeEvent_second v ((j-1)/2)).symm ▸ View.second hi
  · have bound := (List.getElem?_eq_some_iff.mp h).1
    simp [ringEvents] at bound
    let i := j - first n
    have hi : i < k := by dsimp [i]; omega
    have eq : j = out n i := by dsimp [out, i]; omega
    rw [eq, atRead v n k s hi] at h
    cases h
    exact eq ▸ View.read hi

def ringRF (n k : Nat) (s : Nat → Source) : Rel :=
  fun a b ↦ ∃ i, i < k ∧ a = sourceIndex n i (s i) ∧ b = out n i

private theorem source_before_writes {s : Nat → Source} (hi : i < n) : sourceIndex n i (s i) < first n := by
  have hn := next_lt hi
  cases s i <;> simp [sourceIndex, first, second] <;> omega

theorem ringRF_valid (v : Nat → A) (hk : k ≤ n) (s : Nat → Source) :
    ReadsFrom (ringEvents v n s k) (ringRF n k s) := by
  constructor
  · rintro _ _ ⟨i, hi, rfl, rfl⟩
    have bound : sourceIndex n i (s i) < first n := source_before_writes (s := s) (by omega)
    refine ⟨by unfold out; omega, writeEvent v _, atWrite v n k s bound,
      readEvent v n s i, atRead v n k s hi, rfl, rfl, rfl, rfl⟩
  · intro j r h kind
    cases view h with
    | nul => cases kind
    | first => cases kind
    | second => cases kind
    | @read i hi =>
      refine ⟨sourceIndex n i (s i), ⟨i, hi, rfl, rfl⟩, ?_⟩
      rintro a ⟨j, _, eq, outs⟩
      have : j = i := by unfold out at outs; omega
      simpa [this] using eq

theorem ringRF_unique (v : Nat → A) (injective : ∀ a b, v a = v b → a = b)
    (valid : ReadsFrom (ringEvents v n s k) rf) : rf = ringRF n k s := by
  have sound : ∀ a b, rf a b → ringRF n k s a b := by
    intro a b edge
    obtain ⟨_, w, hw, r, hr, wk, rk, _, value⟩ := valid.1 a b edge
    cases view (Option.mem_def.mp hr) with
    | nul => cases rk
    | first => cases rk
    | second => cases rk
    | @read i hi =>
      have wv : w.value = v a := by cases view (Option.mem_def.mp hw) <;> first | rfl | cases wk
      exact ⟨i, hi, injective _ _ (wv.symm.trans value), rfl⟩
  funext a b
  apply propext
  refine ⟨sound a b, ?_⟩
  rintro ⟨i, hi, rfl, rfl⟩
  obtain ⟨c, edge, _⟩ := valid.2 (out n i) (readEvent v n s i) (atRead v n k s hi) rfl
  obtain ⟨j, _, eq, outs⟩ := sound _ _ edge
  have : j = i := by unfold out at outs; omega
  subst j
  simpa only [eq] using edge

private inductive RingPO (n k : Nat) : Rel where
  | writes (hi : i < n) : RingPO n k (first i) (second i)
  | firstRead (hi : i < n) (hr : i < k) : RingPO n k (first i) (out n i)
  | secondRead (hi : i < n) (hr : i < k) : RingPO n k (second i) (out n i)

private theorem ringPO_sound (h : programOrder (ringEvents v n s k) a b) : RingPO n k a b := by
  obtain ⟨lt, u, hu, w, hw, thread⟩ := h
  have vu := view (Option.mem_def.mp hu)
  have vw := view (Option.mem_def.mp hw)
  cases vu <;> cases vw <;> simp [writeEvent, readEvent] at thread <;> subst_vars <;>
    first | exact .writes (by assumption) | exact .firstRead (by assumption) (by assumption) |
      exact .secondRead (by assumption) (by assumption) | (simp [first, second, out] at lt <;> omega)

private theorem ringPO_complete (h : RingPO n k a b) : programOrder (ringEvents v n s k) a b := by
  have f (i : Nat) (hi : i < n) :
      (ringEvents v n s k)[first i]? = some ⟨.write, some i, (), v (first i)⟩ := by
    rw [← writeEvent_first]
    exact atWrite v n k s (by simp [first]; omega)
  have g (i : Nat) (hi : i < n) :
      (ringEvents v n s k)[second i]? = some ⟨.write, some i, (), v (second i)⟩ := by
    rw [← writeEvent_second]
    exact atWrite v n k s (by simp [first,second]; omega)
  cases h with
  | @writes i hi =>
    exact ⟨by simp [first,second], _, f i hi, _, g i hi, rfl⟩
  | @firstRead i hi hr =>
    exact ⟨by simp [first,out]; omega, _, f i hi, _, atRead v n k s hr, rfl⟩
  | @secondRead i hi hr =>
    exact ⟨by simp [first,second,out]; omega, _, g i hi, _, atRead v n k s hr, rfl⟩

private abbrev HBEdge (n k : Nat) (s : Nat → Source) := join (RingPO n k) (ringRF n k s)

private theorem edge_into_write (e : HBEdge n k s a b) (hb : b < first n) :
    ∃ i, i < n ∧ a = first i ∧ b = second i := by
  rcases e with po | ⟨i, _, _, rfl⟩
  · cases po with
    | writes hi => exact ⟨_, hi, rfl, rfl⟩
    | firstRead | secondRead => simp [out] at hb <;> omega
  · simp [out] at hb <;> omega

private theorem hb_into_write (p : Reach (HBEdge n k s) a b) (hb : b < first n) :
    ∃ i, i < n ∧ a = first i ∧ b = second i := by
  cases p with
  | edge e => exact edge_into_write e hb
  | tail prior e =>
    obtain ⟨i, hi, rfl, _⟩ := edge_into_write e hb
    have bound : first i < first n := by simp [first]; omega
    cases prior with
    | edge e | tail _ e =>
      obtain ⟨j, _, _, eq⟩ := edge_into_write e bound
      simp [first, second] at eq
      omega

private theorem edge_into_read (e : HBEdge n k s a (out n i)) :
    a = first i ∨ a = second i ∨ a = sourceIndex n i (s i) := by
  rcases e with po | ⟨j, _, ha, eq⟩
  · generalize target : out n i = b at po
    cases po with
    | writes => simp [out, first, second] at target; omega
    | firstRead => simp [out] at target; subst_vars; exact .inl rfl
    | secondRead => simp [out] at target; subst_vars; exact .inr (.inl rfl)
  · have : j = i := by simp [out] at eq; omega
    exact .inr (.inr (this ▸ ha))

private theorem hb_into_read (hk : k ≤ n) (hi : i < k) (p : Reach (HBEdge n k s) a (out n i)) :
    a = first i ∨ a = second i ∨ a = sourceIndex n i (s i) := by
  have hi' : i < n := by omega
  cases p with
  | edge e => exact edge_into_read e
  | tail prior e =>
    rcases edge_into_read e with eq | eq | eq
    · rw [eq] at prior
      obtain ⟨j, _, _, bad⟩ := hb_into_write prior (by simp [first]; omega)
      simp [first, second] at bad
      omega
    · rw [eq] at prior
      obtain ⟨j, _, ha, eq⟩ := hb_into_write prior (by simp [first, second]; omega)
      have : i = j := by simp [second] at eq; omega
      exact .inl (this ▸ ha)
    · rw [eq] at prior
      obtain ⟨j, _, ha, eq⟩ := hb_into_write prior (source_before_writes (s := s) hi')
      cases mode : s i with
      | nul => simp [mode, sourceIndex, second] at eq
      | own =>
        simp [mode, sourceIndex, second] at eq
        have : i = j := by omega
        exact .inl (this ▸ ha)
      | next => simp [mode, sourceIndex, first, second] at eq; omega

private inductive RingCo (n k : Nat) (s : Nat → Source) : Rel where
  | own (hi : i < n) : RingCo n k s (first i) (second i)
  | firstNul (hi : i < n) : RingCo n k s (first i) 0
  | secondNul (hi : i < n) : RingCo n k s (second i) 0
  | firstNext (hi : i < k) (hs : s i = .next) : RingCo n k s (first i) (first (next n i))
  | secondNext (hi : i < k) (hs : s i = .next) : RingCo n k s (second i) (first (next n i))

private theorem ringCo_sound (hk : k ≤ n)
    (co : (proseGraph (ringEvents v n s k) (ringRF n k s)).co () a b) : RingCo n k s a b := by
  obtain ⟨_, _, ne, c, hb, i, hi, rfl, rfl⟩ := co
  have hi' : i < n := by omega
  have path := hb.mono (fun _ _ e => e.elim (fun po => Or.inl (ringPO_sound po)) Or.inr)
  rcases hb_into_read hk hi path with rfl | rfl | eq
  · cases h : s i with
    | nul => simpa [sourceIndex, h] using RingCo.firstNul (s := s) hi'
    | own => simpa [sourceIndex, h] using RingCo.own (s := s) hi'
    | next => simpa [sourceIndex, h] using RingCo.firstNext hi h
  · cases h : s i with
    | nul => simpa [sourceIndex, h] using RingCo.secondNul (s := s) hi'
    | own => exact False.elim (ne (by simp [sourceIndex, h]))
    | next => simpa [sourceIndex, h] using RingCo.secondNext hi h
  · exact False.elim (ne eq)

private def rotate (n pivot i : Nat) : Nat :=
  if i ≤ pivot then n - (pivot + 1) + i else i - (pivot + 1)

private theorem rotate_bound (hi : i < n) (hc : pivot < n) : rotate n pivot i < n := by
  unfold rotate
  split <;> omega

private theorem rotate_step (hi : i < n) (hc : pivot < n) (hne : i ≠ pivot) :
    rotate n pivot i < rotate n pivot (next n i) := by
  unfold next
  split <;> simp only [rotate] <;> split <;> split <;> omega

private def rank (n pivot a : Nat) : Nat :=
  if a = 0 then 2*n else if a < first n then 2*rotate n pivot ((a-1)/2) + (a-1)%2 else a

private theorem rank_first (hi : i < n) : rank n pivot (first i) = 2*rotate n pivot i := by
  have bound : first i < first n := by simp [first]; omega
  simp [rank, first, hi]

private theorem rank_second (hi : i < n) : rank n pivot (second i) = 2*rotate n pivot i+1 := by
  have bound : second i < first n := by simp [first,second]; omega
  have thread : (second i - 1)/2 = i := by simp [second]; omega
  have parity : (second i - 1)%2 = 1 := by simp [second] <;> omega
  simp only [rank, show second i ≠ 0 by simp [second], ↓reduceIte, bound, thread, parity]

private theorem rank_read : rank n pivot (out n i) = out n i := by
  have positive : out n i ≠ 0 := by simp [out, first] <;> omega
  have ge : ¬ out n i < first n := by simp [out]
  simp [rank, positive, ge]

private theorem rank_source {s : Nat → Source} (hc : pivot < n) (hi : i < n) :
    rank n pivot (sourceIndex n i (s i)) ≤ 2*n := by
  cases s i with
  | nul => simp [sourceIndex, rank]
  | own =>
    rw [sourceIndex, rank_second hi]
    have := rotate_bound hi hc
    omega
  | next =>
    rw [sourceIndex, rank_first (next_lt hi)]
    have := rotate_bound (next_lt hi) hc
    omega

/-- A missing link breaks the write cycle. Rotating the thread order at
that link ranks every remaining graph edge strictly forward. -/
theorem ringRA_of_missing (hk : k ≤ n) (hc : pivot < n)
    (missing : pivot < k → s pivot ≠ .next) :
    (proseGraph (ringEvents v n s k) (ringRF n k s)).RA := by
  have valid := ringRF_valid v hk s
  refine ⟨(traceGraph_forward valid).acyclic, ?_⟩
  have increasing : ∀ a b,
      join (join (programOrder (ringEvents v n s k)) (ringRF n k s))
        ((proseGraph (ringEvents v n s k) (ringRF n k s)).co ()) a b → rank n pivot a < rank n pivot b := by
    rintro a b ((po | ⟨i, hi, rfl, rfl⟩) | co)
    · cases ringPO_sound po with
      | writes hi => rw [rank_first hi, rank_second hi]; omega
      | firstRead hi _ =>
        rw [rank_first hi, rank_read]
        have := rotate_bound hi hc
        simp [out, first]; omega
      | secondRead hi _ =>
        rw [rank_second hi, rank_read]
        have := rotate_bound hi hc
        simp [out, first]; omega
    · rw [rank_read]
      have bound : rank n pivot (sourceIndex n i (s i)) ≤ 2*n := rank_source hc (by omega)
      simp [out, first]; omega
    · cases ringCo_sound hk co with
      | own hi => rw [rank_first hi, rank_second hi]; omega
      | firstNul hi =>
        rw [rank_first hi]
        have := rotate_bound hi hc
        simp [rank]; omega
      | secondNul hi =>
        rw [rank_second hi]
        have := rotate_bound hi hc
        simp [rank]; omega
      | @firstNext i hi hs =>
        have hi' : i < n := by omega
        have ne : i ≠ pivot := fun eq => missing (eq ▸ hi) (eq ▸ hs)
        rw [rank_first hi', rank_first (next_lt hi')]
        have := rotate_step hi' hc ne
        omega
      | @secondNext i hi hs =>
        have hi' : i < n := by omega
        have ne : i ≠ pivot := fun eq => missing (eq ▸ hi) (eq ▸ hs)
        rw [rank_second hi', rank_first (next_lt hi')]
        have := rotate_step hi' hc ne
        omega
  let r := join (join (programOrder (ringEvents v n s k)) (ringRF n k s))
    ((proseGraph (ringEvents v n s k) (ringRF n k s)).co ())
  have all {a b : Nat} (p : Reach r a b) : rank n pivot a < rank n pivot b := by
    induction p with
    | edge e => exact increasing _ _ e
    | tail _ e ih => exact Nat.lt_trans ih (increasing _ _ e)
  rintro ⟨⟩ a p
  exact Nat.lt_irrefl _ (all p)

/-- When every output reads the next thread's first write, alternating
program order and coherence closes the write cycle. -/
theorem ring_not_RA (hn : 0 < n) (success : ∀ i, i < n → s i = .next) :
    ¬ (proseGraph (ringEvents v n s n) (ringRF n n s)).RA := by
  let g := proseGraph (ringEvents v n s n) (ringRF n n s)
  let rel := join (join g.po g.rf) (g.co ())
  have po (i : Nat) (hi : i < n) : rel (first i) (second i) :=
    .inl (.inl (ringPO_complete (.writes hi)))
  have co (i : Nat) (hi : i < n) : rel (second i) (first (next n i)) := by
    have hi' := next_lt hi
    have write (j : Nat) (hj : j < first n) : writeOn (ringEvents v n s n) () j :=
      ⟨writeEvent v j, atWrite v n n s hj, rfl, rfl⟩
    refine .inr ⟨write _ (by simp [first, second]; omega), write _ (by simp [first]; omega),
      by simp [first, second]; omega, out n i,
      .edge (.inl (ringPO_complete (.secondRead hi hi))), i, hi, ?_, rfl⟩
    simp [success i hi, sourceIndex]
  have chain (i : Nat) (hi : i < n) : Reach rel (first 0) (second i) := by
    induction i with
    | zero => exact .edge (po 0 hn)
    | succ i ih =>
      have earlier : i < n := by omega
      have step := co i earlier
      rw [show next n i = i+1 by simp [next, hi]] at step
      exact .tail (.tail (ih earlier) step) (po _ hi)
  have last := co (n-1) (by omega)
  rw [show next n (n-1) = 0 by unfold next; split <;> omega] at last
  exact fun safe => safe.2 () (first 0) (.tail (chain (n-1) (by omega)) last)

end RA.PSPACE.Repaired
