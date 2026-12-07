import ReversalFormal.AllLongReadObstruction

namespace ReversalFormal.ExitObstructions
open scoped Pointwise
open ReversalFormal.ShortestCircular

/-- The commuting square of two nonzero translations cannot preserve two
patterns differing at precisely one point. -/
theorem one_flip_free {G : Type*} [AddCommGroup G] (X Y : G → Bool) (z : G)
    (diff : X z≠Y z) (eq : ∀ w, w≠z → X w=Y w) :
    (∀ a : G, (∀ w, X (a+w)=X w) → a=0) ∨
      (∀ b : G, (∀ w, Y (b+w)=Y w) → b=0) := by
  classical
  by_contra! H
  obtain ⟨⟨a,pa,na⟩,⟨b,pb,nb⟩⟩ := H
  have notA : a+z≠z := fun E => na (add_right_cancel (E.trans (zero_add z).symm))
  have notB : b+z≠z := fun E => nb (add_right_cancel (E.trans (zero_add z).symm))
  by_cases E : a+b=0
  · have J : b+(a+z)=z := by rw [←add_assoc,add_comm b a,E,zero_add]
    have K := pb (a+z)
    rw [J,←eq _ notA,pa] at K
    exact diff K.symm
  · have notAB : a+(b+z)≠z := by
      rw [←add_assoc]
      exact fun J => E (add_right_cancel (J.trans (zero_add z).symm))
    apply diff
    calc
      X z = X (a+z) := (pa z).symm
      _ = Y (a+z) := eq _ notA
      _ = Y (b+(a+z)) := (pb _).symm
      _ = Y (a+(b+z)) := by rw [add_left_comm b a]
      _ = X (a+(b+z)) := (eq _ notAB).symm
      _ = X (b+z) := pa _
      _ = Y (b+z) := eq _ notB
      _ = Y z := pb _

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

theorem long_one_flip_full (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X Y : Mask (F.CoreState D)) (z : PairOrbits.Points p h)
    (diff : X z.val≠Y z.val) (eq : ∀ w, w≠z.val → X w=Y w) :
    Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X) ∨
      Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h Y) := by
  classical
  let m := cyclePeriod p h
  letI : NeZero m := ⟨(cycle_period_pos p h).ne'⟩
  let e := PairOrbits.pointCoordinates p h
  let A (w : ZMod m) := X (e.symm w).val
  let B (w : ZMod m) := Y (e.symm w).val
  have d : A (e z)≠B (e z) := by simpa [A,B] using diff
  have E (w : ZMod m) (nw : w≠e z) : A w=B w := by
    apply eq
    intro same
    exact nw (e.symm.injective (Subtype.ext (same.trans
      (congrArg Subtype.val (e.symm_apply_apply z)).symm)))
  have step (U : Mask (F.CoreState D))
      (H : ∀ a : ZMod m, (∀ w, U (e.symm (a+w)).val=U (e.symm w).val) → a=0) :
      Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h U) := by
    rw [←PairOrbits.point_period_card p h,long_shift_count_exact]
    apply full_orbit
    intro a ha
    apply H a
    intro w
    have J : U (e.symm (a+w)).val=true ↔ U (e.symm w).val=true := by
      let S := longOccupied D F p h (fun z => U z.val)
      have L := Finset.add_mem_vadd_finset_iff a (s:=S) (b:=w)
      rw [ha] at L
      simpa only [S,longOccupied,mem_occupied,Function.comp_apply] using L
    cases E1 : U (e.symm (a+w)).val <;> cases E2 : U (e.symm w).val <;> simp [E1,E2] at J ⊢
  exact (one_flip_free A B (e z) d E).imp (step X) (step Y)

/-- If any missing output has a gate predecessor and a long input is unread,
two predecessor choices differing only at that input give full long period. -/
theorem gate_missing_full_long (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (Y P : Mask (F.CoreState D)) (miss : ¬F.CoreHit D Y) (E : ordinaryGate D F (!a) P=Y)
    (z : PairOrbits.Points p h) (unread : ¬reads D F (!a) z.val) :
    ∃ W : Mask (F.CoreState D), (¬F.CoreHit D W) ∧
      Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h W) := by
  classical
  let P' (w : F.CoreState D) := if w=z.val then !P w else P w
  have E' : ordinaryGate D F (!a) P'=Y :=
    (ordinaryGate_same_on_reads D F (!a) P' P (fun w R => by
      have n : w≠z.val := fun e => unread (e ▸ R)
      simp [P',n])).trans E
  have d : P z.val≠P' z.val := by simpa [P'] using (Bool.not_ne_self (P z.val)).symm
  have e (w : F.CoreState D) (N : w≠z.val) : P w=P' w := by simp [P',N]
  rcases long_one_flip_full D F p h P P' z d e with B|B
  · exact ⟨P,missing_gate_predecessor D F (!a) Y P miss E,B⟩
  · exact ⟨P',missing_gate_predecessor D F (!a) Y P' miss E',B⟩

end DFA
end ReversalFormal.ExitObstructions
