import ReversalFormal.LongWeightBudget

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def setBit (P : Mask (F.CoreState D)) (q : F.CoreState D) (b : Bool) :
    Mask (F.CoreState D) := fun z => if z=q then b else P z

@[simp] theorem setBit_at (P : Mask (F.CoreState D)) (q : F.CoreState D) (b : Bool) :
    setBit D F P q b q=b := if_pos rfl

theorem setBit_other (P : Mask (F.CoreState D)) (q z : F.CoreState D) (b : Bool) (ne : z≠q) :
    setBit D F P q b z=P z := if_neg ne

theorem gate_set_unread (b : Bool) (P : Mask (F.CoreState D)) (q : F.CoreState D) (v : Bool)
    (free : ¬reads D F b q) :
    ordinaryGate D F b (setBit D F P q v)=ordinaryGate D F b P := by
  apply ordinaryGate_same_on_reads
  intro z r
  exact setBit_other D F P q z v (fun E => free (E ▸ r))

theorem set_true_longWeight (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (P : Mask (F.CoreState D)) (q : PairOrbits.Points p h) (hq : P q.val=false) :
    longWeight D F p h (setBit D F P q.val true)=longWeight D F p h P+1 := by
  classical
  let c := PairOrbits.pointCoordinates p h
  have ne : c q∉longOccupied D F p h (fun z => P z.val) := by simp [longOccupied,c,hq]
  have eq : longOccupied D F p h (fun z => setBit D F P q.val true z.val) =
      insert (c q) (longOccupied D F p h (fun z => P z.val)) := by
    ext w
    unfold longOccupied
    simp only [Finset.mem_insert,mem_occupied,Function.comp_apply]
    change setBit D F P q.val true (c.symm w).val=true ↔
      w=c q ∨ P (c.symm w).val=true
    by_cases E : w=c q
    · subst w
      rw [c.symm_apply_apply,setBit_at]
      simp
    · have neq : (c.symm w).val≠q.val := fun J =>
        E (c.symm.injective (Subtype.ext (J.trans (congrArg Subtype.val (c.symm_apply_apply q)).symm)))
      rw [setBit_other D F P q.val _ true neq]
      simp [E]
  unfold longWeight
  rw [eq,Finset.card_insert_of_notMem ne]

theorem long_full_size_has_hole (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (fullsize : Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X)) :
    ∃ z : PairOrbits.Points p h, X z.val=false := by
  classical
  by_contra! noHole
  have full (z : PairOrbits.Points p h) : X z.val=true := by cases E : X z.val <;> simp_all
  have H : Subsingleton (longShiftMasks D F p h X) := by
    constructor
    intro U V
    apply Subtype.ext
    obtain ⟨i,I⟩ := U.prop
    obtain ⟨j,J⟩ := V.prop
    change (fun z : PairOrbits.Points p h => X ((p^i) z.val))=U.val at I
    change (fun z : PairOrbits.Points p h => X ((p^j) z.val))=V.val at J
    rw [←I,←J]
    funext z
    have inL (n : ℕ) : (p^n) z.val∈PairOrbits.Points p h := by
      rw [←zpow_natCast]
      exact (PairOrbits.points_shift_iff p h z.val _).2 z.prop
    exact (full ⟨_,inL i⟩).trans (full ⟨_,inL j⟩).symm
  have inj : Function.Injective (fun _ : longShiftMasks D F p h X => ()) := fun x y _ => H.elim x y
  have small : Nat.card (longShiftMasks D F p h X)≤1 := by
    simpa using Nat.card_le_card_of_injective _ inj
  omega

/-- An unread short bit can be made nonconstant first. Flipping an unread
long bit then gives a full long orbit, contradicting the budget. -/
theorem no_short_unread_of_compatible_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hr : Nat.card (Outside p h)=3) (cop : (cyclePeriod p h).Coprime 3)
    (period : ∀ z : Outside p h, cyclePeriod p z.val=3)
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (Y P : Mask (F.CoreState D)) (Ym : ¬F.CoreHit D Y)
    (EP : ordinaryGate D F (!a) P=Y)
    (z : PairOrbits.Points p h) (long : ¬reads D F (!a) z.val) :
    ∀ q : Outside p h, reads D F (!a) q.val := by
  classical
  intro q
  by_contra qn
  let e : Outside p h ≃ Fin 3 := Finite.equivFinOfCardEq hr
  have other : ∃ i : Fin 3, i≠e q := by
    have B : ∀ x : Fin 3, ∃ y : Fin 3, y≠x := by decide
    exact B _
  obtain ⟨i,inQ⟩ := other
  let r := e.symm i
  have rq : r.val≠q.val := fun E => inQ ((e.apply_symm_apply i).symm.trans (congrArg e (Subtype.ext E)))
  let A := setBit D F P q.val (!P r.val)
  let B := setBit D F A z.val (!A z.val)
  have EY : ordinaryGate D F (!a) A=Y := (gate_set_unread D F (!a) P q.val _ qn).trans EP
  have BY : ordinaryGate D F (!a) B=Y := (gate_set_unread D F (!a) A z.val _ long).trans EY
  have Am := missing_gate_predecessor D F (!a) Y A Ym EY
  have Bm := missing_gate_predecessor D F (!a) Y B Ym BY
  have diff : A z.val≠B z.val := by
    change A z.val≠setBit D F A z.val (!A z.val) z.val
    rw [setBit_at]
    exact (Bool.not_ne_self _).symm
  have agree (w : F.CoreState D) (W : w≠z.val) : A w=B w :=
    (setBit_other D F A z.val w _ W).symm
  have Ad : A q.val≠A r.val := by
    change setBit D F P q.val (!P r.val) q.val≠setBit D F P q.val (!P r.val) r.val
    rw [setBit_at,setBit_other D F P q.val r.val _ rq]
    exact Bool.not_ne_self _
  have Bd : B q.val≠B r.val := by
    change setBit D F A z.val _ q.val≠setBit D F A z.val _ r.val
    rw [setBit_other D F A z.val q.val _ (fun E => q.prop (E.symm ▸ z.prop)),
      setBit_other D F A z.val r.val _ (fun E => r.prop (E.symm ▸ z.prop))]
    exact Ad
  rcases long_one_flip_full D F p h A B z diff agree with X|X
  · have hole := long_full_size_has_hole D F p h A (by omega) X
    exact Ad (full_long_missing_short_constant D F a p hp h he hl cop period hr hd A Am hole X q r)
  · have hole := long_full_size_has_hole D F p h B (by omega) X
    exact Bd (full_long_missing_short_constant D F a p hp h he hl cop period hr hd B Bm hole X q r)

/-- The two unread inputs are both on the long circle; their fiber supplies
a three-mask chain of consecutive weights. Adjacent masks differ in one bit. -/
theorem three_consecutive_predecessors (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (Y P : Mask (F.CoreState D)) (EP : ordinaryGate D F (!a) P=Y)
    (two : Nat.card {z // ¬reads D F (!a) z}=2)
    (noShort : ∀ q : Outside p h, reads D F (!a) q.val) :
    ∃ A B C : Mask (F.CoreState D), ordinaryGate D F (!a) A=Y ∧
      ordinaryGate D F (!a) B=Y ∧ ordinaryGate D F (!a) C=Y ∧
      longWeight D F p h B=longWeight D F p h A+1 ∧
      longWeight D F p h C=longWeight D F p h A+2 ∧
      (Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h A) ∨
        Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h B)) ∧
      (Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h B) ∨
        Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h C)) := by
  classical
  let e : {z // ¬reads D F (!a) z} ≃ Fin 2 := Finite.equivFinOfCardEq two
  let u := e.symm 0
  let v := e.symm 1
  have uv : u.val≠v.val := fun E =>
    (by decide : (0 : Fin 2)≠1) ((e.apply_symm_apply 0).symm.trans
      ((congrArg e (Subtype.ext E : u=v)).trans (e.apply_symm_apply 1)))
  have ul : u.val∈PairOrbits.Points p h := by by_contra E; exact u.prop (noShort ⟨u.val,E⟩)
  have vl : v.val∈PairOrbits.Points p h := by by_contra E; exact v.prop (noShort ⟨v.val,E⟩)
  let A := setBit D F (setBit D F P v.val false) u.val false
  let B := setBit D F A u.val true
  let C := setBit D F B v.val true
  have EA : ordinaryGate D F (!a) A=Y := by
    unfold A
    rw [gate_set_unread D F _ _ _ _ u.prop,gate_set_unread D F _ _ _ _ v.prop,EP]
  have EB : ordinaryGate D F (!a) B=Y := (gate_set_unread D F _ _ _ _ u.prop).trans EA
  have EC : ordinaryGate D F (!a) C=Y := (gate_set_unread D F _ _ _ _ v.prop).trans EB
  have Au : A u.val=false := by simp [A]
  have Bu : B u.val=true := by simp [B]
  have Bv : B v.val=false := by
    unfold B A
    rw [setBit_other D F _ _ _ _ uv.symm,setBit_other D F _ _ _ _ uv.symm,setBit_at]
  have Cv : C v.val=true := by simp [C]
  have wB := set_true_longWeight D F p h A ⟨u.val,ul⟩ Au
  have wC := set_true_longWeight D F p h B ⟨v.val,vl⟩ Bv
  change longWeight D F p h B=longWeight D F p h A+1 at wB
  change longWeight D F p h C=longWeight D F p h B+1 at wC
  exact ⟨A,B,C,EA,EB,EC,wB,by omega,
    long_one_flip_full D F p h A B ⟨u.val,ul⟩ (by rw [Au,Bu]; decide)
      (fun w ne => (setBit_other D F A u.val w true ne).symm),
    long_one_flip_full D F p h B C ⟨v.val,vl⟩ (by rw [Bv,Cv]; decide)
      (fun w ne => (setBit_other D F B v.val w true ne).symm)⟩

end ReversalFormal.ExitObstructions
