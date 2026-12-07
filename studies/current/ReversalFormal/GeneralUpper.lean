import ReversalFormal.GeneralSingletons

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (ActualTrap Region image turn turn_period turn_add
  turn_start turn_add_cancel single emptyMask)

def longSpec (P : Spec l d) : CoprimeThree.Spec l :=
  ⟨P.pivot,P.pivot_ne_zero,P.perm,P.fixes_zero⟩

def CoreOnly (X : Mask (Pos l d m)) : Prop :=
  X .finish = false ∧ X .dead = false

def holes (X : Mask (Pos l d m)) : Region l := fun x => X (.long x) = false

def Good (P : Spec l d) (Z : Region l) : Prop :=
  ¬∃ F : Region l → Prop, ActualTrap (longSpec P) F ∧
      ∃ U, F U ∧ ∀ x, Z x → U x

theorem core_pre (P : Spec l d) (a : Bool) {X : Mask (Pos l d m)}
    (h : CoreOnly X) : CoreOnly (pre (machine P m) a X) := by
  cases a <;> exact ⟨h.2,h.2⟩

theorem empty_good (P : Spec l d) (m : Nat) :
    Good P (holes (emptyMask : Mask (Pos l d m))) := by
  rintro ⟨F,trap,U,hu,cov⟩
  obtain ⟨r,nr⟩ := trap.proper U hu
  exact nr (cov r rfl)

theorem long_single_good (P : Spec l d) (m : Nat) (a : L l) :
    Good P (holes (single (Pos.long (d:=d) (m:=m) a))) := by
  rintro ⟨F,trap,U,mem,cov⟩
  obtain ⟨r,nr⟩ := trap.proper U mem
  obtain ⟨s,ns,hs⟩ := turn_add_cancel r P.pivot P.pivot_ne_zero
  have others (x : L l) (hx : x≠a) : U x :=
    cov x (by simp [holes,single,hx])
  have hr : r=a := by by_contra e; exact nr (others r e)
  have hp := trap.closed U mem s (others s (by rwa [←hr]))
  exact nr (hs ▸ hp)

theorem good_pre (P : Spec l d) (X : Mask (Pos l d m)) (hc : CoreOnly X)
    (hg : Good P (holes X)) (a : Bool) : Good P (holes (pre (machine P m) a X)) := by
  rintro ⟨F,trap,U,hu,cov⟩
  apply hg
  cases a with
  | true =>
    refine ⟨F,trap,_,trap.spin U hu,?_⟩
    intro y hy
    let x := turn y ((l+1)-1)
    have e : turn x 1=y := by
      unfold x
      rw [turn_add,show (l+1)-1+1=l+1 by omega,turn_period]
    exact ⟨x,cov x (by change holes X (turn x 1); rwa [e]),e⟩
  | false =>
    have h0 : U 0 := cov 0 (by simpa [holes,pre,machine,gate] using hc.1)
    have hp : U P.pivot := by
      simpa [longSpec,turn_start] using trap.closed U hu 0 h0
    refine ⟨F,trap,_,trap.zeroAnchor U hu h0,?_⟩
    intro y hy
    let x := P.perm.invFun y
    have e : P.perm.toFun x=y := P.perm.right_inv y
    refine ⟨x,?_,e⟩
    by_cases he : x=0
    · exact he.symm ▸ h0
    by_cases ha : x=P.pivot
    · exact ha.symm ▸ hp
    apply cov
    change X (gate P (.long x)) = false
    simpa [holes,gate,he,ha,e] using hy

theorem first_pre (P : Spec l d) (m : Nat) :
    pre (machine P m) false (machine P m).final = single (.long 0) := by
  funext x
  cases x with
  | long i =>
    by_cases hi : i=0 <;> by_cases hj : i=P.pivot <;> simp [pre,machine,gate,single,hi,hj,P.pivot_ne_zero]
  | short i =>
    by_cases h : i=0 ∨ i=dup l d
    · simp [pre,machine,gate,single,h]
    · by_cases e : i=splice l d
      · subst i
        by_cases hm : 0<m <;> simp [pre,machine,gate,single,h,chainHead,hm]
      · simp [pre,machine,gate,single,h,e]
  | chain i => by_cases h : i.val+1<m <;> simp [pre,machine,gate,nextChain,single,h]
  | finish | dead => rfl

theorem good_play (P : Spec l d) (X : Mask (Pos l d m)) (w : Word)
    (hc : CoreOnly X) (hg : Good P (holes X)) :
    CoreOnly (play (machine P m) X w) ∧ Good P (holes (play (machine P m) X w)) := by
  induction w generalizing X with
  | nil => exact ⟨hc,hg⟩
  | cons a w ih => exact ih _ (core_pre P a hc) (good_pre P X hc hg a)

theorem obstruction_upper (P : Spec l d) (m : Nat) (w : Word) (hw : w≠[]) :
    CoreOnly (play (machine P m) (machine P m).final w) ∧
      Good P (holes (play (machine P m) (machine P m).final w)) := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    rw [play_cons]
    cases a with
    | false =>
      rw [first_pre]
      exact good_play _ _ _ ⟨rfl,rfl⟩ (long_single_good P m 0)
    | true =>
      have e : pre (machine P m) true (machine P m).final = emptyMask := by
        funext x
        cases x <;> rfl
      rw [e]
      exact good_play _ _ _ ⟨rfl,rfl⟩ (empty_good P m)


def GoodLong (P : Spec l d) := { B : L l → Bool // Good P (fun x => B x = false) }

noncomputable instance goodLongFintype (P : Spec l d) : Fintype (GoodLong P) := by
  classical
  unfold GoodLong
  infer_instance

abbrev UpperModel (P : Spec l d) (m : Nat) :=
  Unit ⊕ (GoodLong P × ((S d ⊕ Fin m) → Bool))

noncomputable instance upperFinite (P : Spec l d) (m : Nat) : Fintype (UpperModel P m) := by
  classical
  unfold UpperModel GoodLong
  infer_instance

theorem reached_upper_cert (P : Spec l d) {X : Mask (Pos l d m)}
    (hX : Hit P m X) (h : X ≠ (machine P m).final) :
    CoreOnly X ∧ Good P (holes X) := by
  obtain ⟨w,rfl⟩ := hX
  apply obstruction_upper
  rintro rfl
  exact h rfl

noncomputable def upperModel (P : Spec l d) (m : Nat) (X : Reached (machine P m)) :
    UpperModel P m := by
  classical
  exact if h : X.val = (machine P m).final then .inl () else
    .inr (⟨fun i => X.val (.long i),(reached_upper_cert P X.2 h).2⟩,
      fun j => j.elim (fun i => X.val (.short i)) (fun i => X.val (.chain i)))

theorem upperModel_injective (P : Spec l d) (m : Nat) :
    Function.Injective (upperModel P m) := by
  classical
  intro X Y e
  by_cases hx : X.val = (machine P m).final <;> by_cases hy : Y.val = (machine P m).final
  · exact Subtype.ext (hx.trans hy.symm)
  · simp [upperModel,hx,hy] at e
  · simp [upperModel,hx,hy] at e
  · have tx := (reached_upper_cert P X.2 hx).1
    have ty := (reached_upper_cert P Y.2 hy).1
    have ee := e
    unfold upperModel at ee
    rw [dif_neg hx,dif_neg hy] at ee
    have h := Sum.inr.inj ee
    have hlong : (fun i => X.val (.long i)) = fun i => Y.val (.long i) :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have hout : (fun j : S d ⊕ Fin m => j.elim (fun i => X.val (.short i))
        (fun i => X.val (.chain i))) = fun j => j.elim (fun i => Y.val (.short i))
          (fun i => Y.val (.chain i)) := congrArg Prod.snd h
    apply Subtype.ext
    funext x
    cases x with
    | long x => exact congrFun hlong x
    | short x => exact congrFun hout (.inl x)
    | chain x => exact congrFun hout (.inr x)
    | finish => exact tx.1.trans ty.1.symm
    | dead => exact tx.2.trans ty.2.symm

theorem upper_model_card (P : Spec l d) (m : Nat) :
    Nat.card (UpperModel P m) = 1 + Nat.card (GoodLong P) * 2 ^ ((d+1)+m) := by
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fun,Nat.card_sum]
  simp

theorem reverse_card_upper (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) ≤
      1 + Nat.card (GoodLong P) * 2 ^ ((d+1)+m) := by
  let e := reverseResiduals P m hd
  rw [←Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv),←upper_model_card P m]
  exact Nat.card_le_card_of_injective (upperModel P m) (upperModel_injective P m)


/-- The converse reachability property to be proved in each regime.
It is not assumed by the upper bound. -/
def ReachComplete (P : Spec l d) (m : Nat) : Prop :=
  ∀ X : Mask (Pos l d m), CoreOnly X → Good P (holes X) → Hit P m X

theorem upperModel_surjective (P : Spec l d) (m : Nat) (complete : ReachComplete P m) :
    Function.Surjective (upperModel P m) := by
  classical
  intro z
  rcases z with u|⟨B,C⟩
  · cases u
    let x : Reached (machine P m) := ⟨(machine P m).final,⟨[],rfl⟩⟩
    refine ⟨x,?_⟩
    have h : x.val=(machine P m).final := rfl
    simp [upperModel,h]
  · let X : Mask (Pos l d m) := fun
      | .long i => B.val i
      | .short i => C (.inl i)
      | .chain i => C (.inr i)
      | .finish | .dead => false
    have core : CoreOnly X := ⟨rfl,rfl⟩
    let x : Reached (machine P m) := ⟨X,complete X core B.2⟩
    have h : x.val≠(machine P m).final := by
      intro e
      have f := congrFun e .finish
      contradiction
    refine ⟨x,?_⟩
    unfold upperModel
    rw [dif_neg h]
    congr 1
    apply Prod.ext
    · exact Subtype.ext rfl
    · funext j
      cases j <;> rfl

theorem reverse_card_of_complete (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1)
    (complete : ReachComplete P m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1 + Nat.card (GoodLong P) * 2 ^ ((d+1)+m) := by
  let e := reverseResiduals P m hd
  rw [←Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv),
    Nat.card_congr (Equiv.ofBijective (upperModel P m)
      ⟨upperModel_injective P m,upperModel_surjective P m complete⟩), upper_model_card]

end ReversalFormal.GeneralGates
