import ReversalFormal.ExitCycleBudget

namespace ReversalFormal.ExitPairShadow
open ExitObstructions

variable {Q : Type} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _
set_option linter.unusedSectionVars false

/-- A board avoiding all rotated exit pairs can only be a rotated seed.
The zero mask is not pair-avoiding. -/
theorem avoiding_only_seed (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val = D.step x.val a)
    {x y : F.CoreState D} (hx : x∈exits D F (!a)) (hy : y∈exits D F (!a))
    (X : Mask (F.CoreState D))
    (safe : ∀ j : ℤ, X ((p^j) x) = true ∨ X ((p^j) y) = true)
    (hit : F.CoreHit D X) :
    ∃ j : ℕ, X = fun z => entrySeed D F (!a) ((p^j) z) := by
  rcases hit_from_last_gate D F a p hp hit with Z | S | ⟨Y,j,hf,hz,E⟩
  · simpa [Z] using safe 0
  · exact S
  · have G (z : F.CoreState D) (hz' : z∈exits D F (!a)) :
        X ((p^(-(j : ℤ))) z) = false := by
      rw [E]
      change pre D (!a) Y.val ((p^j) ((p^(-(j : ℤ))) z)).val = false
      rw [inverse_shift]
      exact F.pre_exit D (!a) Y.val hf hz z.val (by simpa [exits] using hz')
    exfalso
    exact (safe (-(j : ℤ))).elim
      (fun H => Bool.false_ne_true ((G x hx).symm.trans H))
      (fun H => Bool.false_ne_true ((G y hy).symm.trans H))

/-- A pair-avoiding free cube loses at most one parity to the seed. -/
theorem free_cube_bound (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    {x y : F.CoreState D} (hx : x∈exits D F (!a)) (hy : y∈exits D F (!a))
    (U : Finset (F.CoreState D)) {v : F.CoreState D} (hv : v∈U)
    (ind : ∀ j : ℤ, ¬ ((p^j) x∈U ∧ (p^j) y∈U)) :
    2^(U.card-1) ≤ F.deficit D := by
  classical
  let s := (holes (entrySeed D F (!a))).card
  let N := (U.erase v).powerset
  let changeSet (Z : Finset (F.CoreState D)) := if Z.card % 2 = s % 2 then insert v Z else Z
  have spec (Z : Finset (F.CoreState D)) (H : Z∈N) :
      changeSet Z ⊆ U ∧ (changeSet Z).card % 2 ≠ s % 2 ∧ (changeSet Z).erase v=Z := by
    have P := Finset.mem_powerset.mp H
    have V : v∉Z := fun J => (Finset.mem_erase.mp (P J)).1 rfl
    have Y : Z⊆U := P.trans (Finset.erase_subset _ _)
    dsimp [changeSet]
    split
    · rename_i E
      refine ⟨Finset.insert_subset hv Y, ?_, Finset.erase_insert V⟩
      rw [Finset.card_insert_of_notMem V]
      omega
    · rename_i E
      exact ⟨Y,E,Finset.erase_eq_of_notMem V⟩
  let enc (Z : ↥N) : F.Missing D :=
    ⟨fromHoles (changeSet Z.val), by
      intro hit
      obtain ⟨U',H',_⟩ := spec Z.val Z.prop
      have safe (j : ℤ) :
          fromHoles (changeSet Z.val) ((p^j) x) = true ∨
          fromHoles (changeSet Z.val) ((p^j) y) = true := by
        by_cases X : (p^j) x∈changeSet Z.val
        · right
          have Y : (p^j) y∉changeSet Z.val := fun H => ind j ⟨U' X,U' H⟩
          simp [fromHoles,Y]
        · left
          simp [fromHoles,X]
      obtain ⟨j,J⟩ := avoiding_only_seed D F a p hp hx hy _ safe hit
      have h := congrArg (fun X => (holes X).card) J
      rw [holes_fromHoles,holes_card_comp_perm] at h
      exact H' (congrArg (· % 2) h)⟩
  have inj : Function.Injective enc := by
    intro Z W E
    have H := congrArg (fun X : F.Missing D => (holes X.val).erase v) E
    change (holes (fromHoles (changeSet Z.val))).erase v =
      (holes (fromHoles (changeSet W.val))).erase v at H
    rw [holes_fromHoles,holes_fromHoles,(spec Z.val Z.prop).2.2,(spec W.val W.prop).2.2] at H
    exact Subtype.ext H
  have h := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
  simpa [N,Finset.card_powerset,Finset.card_erase_of_mem hv,PrefixNormalForm.deficit] using h

/-- Distinct exit cycles give a cube with at least half of all
core coordinates. In fact, every mask full on the shorter cycle
is in the pre-gate shadow (apart from the seed). -/
theorem distinct_exit_cycles_bound (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    {x y : F.CoreState D} (hx : x∈exits D F (!a)) (hy : y∈exits D F (!a))
    (diff : y∉PairOrbits.Points p x) :
    2^((Nat.card (F.CoreState D)+1)/2-1) ≤ F.deficit D := by
  classical
  let P (z : F.CoreState D) : Finset (F.CoreState D) :=
    Finset.univ.filter (· ∈ PairOrbits.Points p z)
  have memP (z t : F.CoreState D) : t∈P z ↔ t∈PairOrbits.Points p z := by simp [P]
  have pos (z : F.CoreState D) : 0 < (P z).card :=
    Finset.card_pos.mpr ⟨z,(memP z z).mpr ⟨0,by simp⟩⟩
  have dis : Disjoint (P x) (P y) := by
    apply Finset.disjoint_left.mpr
    intro z X Y
    exact Set.disjoint_left.mp (PairOrbits.points_disjoint p x y diff)
      ((memP x z).mp X) ((memP y z).mp Y)
  have sum : (P x).card + (P y).card ≤ Fintype.card (F.CoreState D) := by
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_univ _
  have aux (z w : F.CoreState D) (hz : z∈exits D F (!a))
      (hw : w∈exits D F (!a)) (h : 2*(P z).card ≤ Fintype.card (F.CoreState D)) :
      2^((Nat.card (F.CoreState D)+1)/2-1) ≤ F.deficit D := by
    let U := (P z)ᶜ
    have uc : U.card = Fintype.card (F.CoreState D)-(P z).card := Finset.card_compl _
    have Pz := pos z
    obtain ⟨v,V⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have K : (Nat.card (F.CoreState D)+1)/2-1 ≤ U.card-1 := by
      rw [Nat.card_eq_fintype_card]; omega
    apply (Nat.pow_le_pow_right (by decide : 0<2) K).trans
    apply free_cube_bound D F a p hp hz hw U V
    intro j J
    have T : (p^j) z∈P z := (memP z _).mpr ⟨j,rfl⟩
    exact (Finset.mem_compl.mp J.1) T
  by_cases H : (P x).card ≤ (P y).card
  · exact aux x y hx hy (by omega)
  · exact aux y x hy hx (by omega)

/-- A permutation's nonloop edges have an independent set covering
at least one third of the vertices. No assumption about the cycle lengths. -/
theorem large_free_set {A : Type} [Fintype A] [DecidableEq A] (q : Equiv.Perm A) :
    ∃ U : Finset A, Fintype.card A≤3*U.card ∧
      ∀ z, q z≠z → ¬ (z∈U ∧ q z∈U) := by
  classical
  let Good (U : Finset A) := ∀ z, q z≠z → ¬ (z∈U ∧ q z∈U)
  let S := Finset.univ.filter Good
  have NE : S.Nonempty := ⟨∅,by simp [S,Good]⟩
  obtain ⟨U,UH,maximal⟩ := Finset.exists_max_image S Finset.card NE
  have H : Good U := (Finset.mem_filter.mp UH).2
  have cover : (Finset.univ : Finset A) ⊆ U ∪ U.image q ∪ U.image q.symm := by
    intro z _
    by_contra F
    have N : z∉U := fun L => F (by simp [L])
    have W : q z∉U := fun L => F (by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q z,L,q.symm_apply_apply z⟩)
    have V : q.symm z∉U := fun L => F (by
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨q.symm z,L,q.apply_symm_apply z⟩)
    have insertGood : Good (insert z U) := by
      intro t ne J
      rcases Finset.mem_insert.mp J.1 with E|I
      · subst t
        rcases Finset.mem_insert.mp J.2 with E|I
        · exact ne E
        · exact W I
      · rcases Finset.mem_insert.mp J.2 with E|L
        · have e : q.symm z=t := by rw [←E,q.symm_apply_apply]
          exact V (e.symm ▸ I)
        · exact H t ne ⟨I,L⟩
    have h := maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,insertGood⟩)
    rw [Finset.card_insert_of_notMem N] at h
    omega
  have C := Finset.card_le_card cover
  rw [Finset.card_univ] at C
  have H₁ := Finset.card_union_le (U ∪ U.image q) (U.image q.symm)
  have H₂ := Finset.card_union_le U (U.image q)
  have H₃ : (U.image q).card≤U.card := Finset.card_image_le
  have H₄ : (U.image q.symm).card≤U.card := Finset.card_image_le
  exact ⟨U,by omega,H⟩

theorem two_exits_exponential (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    {x y : F.CoreState D} (hx : x∈exits D F (!a)) (hy : y∈exits D F (!a)) (ne : x≠y) :
    2^((Nat.card (F.CoreState D)+2)/3-1) ≤ F.deficit D := by
  classical
  by_cases I : y∈PairOrbits.Points p x
  · obtain ⟨j,e⟩ := I
    let q := p^j
    obtain ⟨U,C,H⟩ := large_free_set q
    have pos : 0 < Fintype.card (F.CoreState D) := Fintype.card_pos_iff.mpr ⟨x⟩
    obtain ⟨v,V⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    have K : (Nat.card (F.CoreState D)+2)/3-1 ≤ U.card-1 := by
      rw [Nat.card_eq_fintype_card]; omega
    apply (Nat.pow_le_pow_right (by decide : 0<2) K).trans
    apply free_cube_bound D F a p hp hx hy U V
    intro z
    have W : q ((p^z) x)=(p^z) y := by
      change (p^j) ((p^z) x)=(p^z) y
      rw [←e,Equiv.Perm.zpow_apply_comm]
    rw [←W]
    apply H
    rw [W]
    exact fun E => ne ((p^z).injective E).symm
  · have K : (Nat.card (F.CoreState D)+2)/3-1 ≤ (Nat.card (F.CoreState D)+1)/2-1 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0<2) K).trans
      (distinct_exit_cycles_bound D F a p hp hx hy I)

/-- Exponential rather than affine input to the one-exit normal form.
Here the deficit is already the exact deficit from the reversal bound. -/
theorem single_exit_below_exponential (acc : accessible D)
    (hk : 4≤Nat.card (F.CoreState D))
    (hd : F.deficit D < 2^((Nat.card (F.CoreState D)+2)/3-1)) :
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=F.acceptState ∧ exits D F (!a)={h} := by
  classical
  set k := Nat.card (F.CoreState D)
  set e := (k+2)/3-1
  have ep : 1≤e := by omega
  have gap : e+1≤k-2 := by omega
  have two := Nat.pow_le_pow_right (by decide : 0<2) ep
  have pw := Nat.pow_le_pow_right (by decide : 0<2) gap
  rw [pow_succ] at pw
  have image : ∃ a, F.PermutesCore D a := by
    by_contra H
    push Not at H
    have B := F.two_bad_letters_deficit D (by omega) (H false) (H true)
    change 2^(k-2)-2 ≤ F.deficit D at B
    omega
  obtain ⟨a,p,hp⟩ := image
  have ne : Nonempty (F.CoreState D) := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨h,hh⟩ := exit_to_final_exists D F acc ne a p hp
  have eh : h∈exits D F (!a) := by simp [exits,hh]
  refine ⟨a,p,h,hp,hh,Finset.ext fun x => ?_⟩
  rw [Finset.mem_singleton]
  constructor
  · intro X
    by_contra bad
    exact (not_le_of_gt hd) (two_exits_exponential D F a p hp X eh bad)
  · rintro rfl
    exact eh

/-- Direct state-spectrum formulation: no transition-shape hypothesis. -/
theorem residual_below_exponential (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (nonempty : ∃ w, accepts D w = true)
    (size : 6≤Nat.card (Residuals (accepts D)))
    (budget : 1 + 2^(Nat.card (Residuals (accepts D))-2) -
      Nat.card (Residuals (reverseLang (accepts D))) <
        2^(Nat.card (Residuals (accepts D))/3-1)) :
    let J := prefixNormalForm D acc sep pf nonempty
    ∃ (a : Bool) (p : Equiv.Perm (J.CoreState D)) (h : J.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=J.acceptState ∧ exits D J (!a)={h} := by
  let J := prefixNormalForm D acc sep pf nonempty
  let eq := originalEquiv D acc sep
  have K := Nat.card_congr (Equiv.mk eq.toFun eq.invFun eq.left_inv eq.right_inv)
  rw [←K] at budget size
  have R := J.residual_add_deficit D acc
  have C := J.card_core D
  apply single_exit_below_exponential D J acc (by omega)
  have A : (Nat.card (J.CoreState D)+2)/3-1=Nat.card Q/3-1 := by omega
  rw [A]
  have M : 1 + 2^(Nat.card Q-2) - Nat.card (Residuals (reverseLang (accepts D))) =
      J.deficit D := by omega
  rwa [←M]

/-- The exit cycle is long throughout the exponential window. The
conclusion retains the exact outside-state budget, without rounding logs. -/
theorem long_exit_below_exponential (acc : accessible D)
    (hk : 4≤Nat.card (F.CoreState D))
    (hd : F.deficit D < 2^((Nat.card (F.CoreState D)+2)/3-1)) :
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=F.acceptState ∧ exits D F (!a)={h} ∧
      2≤Nat.card (PairOrbits.Points p h) ∧
      2^Nat.card {x // x∉PairOrbits.Points p h}≤F.deficit D ∧
      Nat.card (PairOrbits.Points p h) +
        Nat.card {x // x∉PairOrbits.Points p h}=Nat.card (F.CoreState D) := by
  classical
  obtain ⟨a,p,h,A,H,E⟩ := single_exit_below_exponential D F acc hk hd
  let k := Nat.card (F.CoreState D)
  let e := (k+2)/3-1
  let l := Nat.card (PairOrbits.Points p h)
  let r := Nat.card {x // x∉PairOrbits.Points p h}
  have K : l+r=k := by
    have X := Nat.card_congr (Equiv.sumCompl (·∈PairOrbits.Points p h))
    rwa [Nat.card_sum] at X
  have L : 2≤l := by
    by_contra bad
    have G := full_cycle_budget_plus_one D F a p A h E
    change 2^r≤1+F.deficit D at G
    have je : e+1≤r := by dsimp [e]; omega
    have W := Nat.pow_le_pow_right (by decide : 0<2) je
    rw [pow_succ] at W
    have ppos : 0<2^e := by positivity
    change F.deficit D<2^e at hd
    omega
  exact ⟨a,p,h,A,H,E,L,full_cycle_budget D F a p A h E L,K⟩

/-- Direct state-spectrum formulation: no transition-shape hypothesis. -/
theorem residual_long_exit_below_exponential (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (nonempty : ∃ w, accepts D w = true)
    (size : 6≤Nat.card (Residuals (accepts D)))
    (budget : 1 + 2^(Nat.card (Residuals (accepts D))-2) -
      Nat.card (Residuals (reverseLang (accepts D))) <
        2^(Nat.card (Residuals (accepts D))/3-1)) :
    let J := prefixNormalForm D acc sep pf nonempty
    ∃ (a : Bool) (p : Equiv.Perm (J.CoreState D)) (h : J.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=J.acceptState ∧ exits D J (!a)={h} ∧
      2≤Nat.card (PairOrbits.Points p h) ∧
      2^Nat.card {x // x∉PairOrbits.Points p h}≤
        1 + 2^(Nat.card (Residuals (accepts D))-2) -
          Nat.card (Residuals (reverseLang (accepts D))) ∧
      Nat.card (PairOrbits.Points p h) +
        Nat.card {x // x∉PairOrbits.Points p h}=Nat.card (Residuals (accepts D))-2 := by
  let J := prefixNormalForm D acc sep pf nonempty
  let eq := originalEquiv D acc sep
  have K := Nat.card_congr (Equiv.mk eq.toFun eq.invFun eq.left_inv eq.right_inv)
  rw [←K] at budget size
  have R := J.residual_add_deficit D acc
  have C := J.card_core D
  have A : (Nat.card (J.CoreState D)+2)/3-1=Nat.card Q/3-1 := by omega
  have M : 1 + 2^(Nat.card Q-2) - Nat.card (Residuals (reverseLang (accepts D))) =
      J.deficit D := by omega
  have B : J.deficit D < 2^((Nat.card (J.CoreState D)+2)/3-1) := by rwa [A,←M]
  obtain ⟨a,p,h,ap,good,one,len,many,split⟩ :=
    long_exit_below_exponential D J acc (by omega) B
  rw [←K,M,←C]
  exact ⟨a,p,h,ap,good,one,len,many,split⟩

#print axioms avoiding_only_seed
#print axioms free_cube_bound
#print axioms distinct_exit_cycles_bound
#print axioms two_exits_exponential
#print axioms residual_below_exponential
#print axioms long_exit_below_exponential
#print axioms residual_long_exit_below_exponential

end ReversalFormal.ExitPairShadow
