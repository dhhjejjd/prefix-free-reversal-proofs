import ReversalFormal.FocusSelection
import ReversalFormal.CosetPhaseCounting

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn single)

theorem fixed_coset_odd_capped (P : Spec l d) (g : Nat)
    (gdef : g=(l+1).gcd P.pivot.val) (perm : PermutesLongCosets P g)
    (odd : P.pivot.val%2=1) (oddImage : OddPivotImage P)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (TG : FocusGood g T) :
    CappedCoreRun P m (canonicalPotential T+1) T := by
  obtain ⟨g',s,c,g'def,E,F,gp,_,hc,cp,qr⟩ := pivot_gcd_reduction_parameters P q2 odd
  have eq : g'=g := g'def.trans gdef.symm
  clear g'def
  subst g'
  let U := reducedPivotSpec P g s c E F gp cp hc perm
  have U1 : U.pivot=turn 0 1 := rfl
  have Q : q l d=q c d := q2.trans qr.symm
  have Hdr : 3*q c d≤d+1 := Q ▸ hd
  have L2 : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have D8 : 8≤d+1 := by obtain ⟨a,A⟩ := D4; omega
  have Uodd : OddPivotImage U := reducedPivot_odd_image P g s c E F gp cp hc perm L2 odd oddImage
  obtain ⟨t,_,tl,ts⟩ := odd_pivot_translation P odd q2 hd
  let fl (k : Nat) : FocusedLift P U m (FocusGood g) :=
    concreteFocusedLift P g s c E F gp cp hc perm Q hd t tl ts k
  have selection (Z : Mask (Pos l d m)) (ZG : FocusGood g Z) (R : 2≤canonicalPotential Z) :
      ∃ k, HasLocalPhase ((fl k).project Z) ∧ 2≤canonicalPotential ((fl k).project Z) :=
    large_aligned_focus P g s c E F gp cp q2 qr odd D8 Z ZG R
  classical
  let kOf (Z : Mask (Pos l d m)) : Nat :=
    if A : FocusGood g Z ∧ 2≤canonicalPotential Z then Classical.choose (selection Z A.1 A.2) else 0
  let lift (Z : Mask (Pos l d m)) := fl (kOf Z)
  refine focused_unit_buffer P U hc (FocusGood g) lift ?_ ?_ ?_ T TG
  · intro Z ZG small
    exact focus_base_run P q2 hd Z ZG.1 small
  · intro Z ZG G
    have E : kOf Z=Classical.choose (selection Z ZG G) := dif_pos (show FocusGood g Z ∧ _ from ⟨ZG,G⟩)
    have h := Classical.choose_spec (selection Z ZG G)
    have k : HasLocalPhase ((lift Z).project Z) ∧ 2≤canonicalPotential ((lift Z).project Z) := by
      change HasLocalPhase ((fl (kOf Z)).project Z) ∧ 2≤canonicalPotential ((fl (kOf Z)).project Z)
      rw [E]; exact h
    let X := (lift Z).project Z
    have XC : CoreOnly X := ZG.1
    have A := odd_pivot_peak_all_lengths U Uodd U1 qr D4 Hdr m0 X XC k.1
    exact ⟨k.2,(coreWordPeakLE_iff_capped U m X _).mp
      ((actualWordPeakLE_iff_core U m X XC _).mp A).2⟩
  · intro Z Y YG YP
    exact focused_singleton_repair P U qr Hdr m0 U1 (FocusGood g) (lift Z) Y YG YP

theorem fixed_coset_odd_actual_peak (P : Spec l d) (g : Nat)
    (gdef : g=(l+1).gcd P.pivot.val) (perm : PermutesLongCosets P g)
    (odd : P.pivot.val%2=1) (oddImage : OddPivotImage P)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (TG : FocusGood g T) :
    ActualWordPeakLE P m T (canonicalPotential T+1) :=
  (actualWordPeakLE_iff_core P m T TG.1 _).mpr ⟨by omega,
    (coreWordPeakLE_iff_capped P m T _).mpr
      (fixed_coset_odd_capped P g gdef perm odd oddImage q2 D4 hd m0 T TG)⟩

theorem fixed_coset_odd_hit_iff (P : Spec l d) (g : Nat)
    (gdef : g=(l+1).gcd P.pivot.val) (perm : PermutesLongCosets P g)
    (odd : P.pivot.val%2=1) (oddImage : OddPivotImage P)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (TC : CoreOnly T) :
    Hit P m T ↔ AllLongCosetsHaveHole g T ∧ HasLocalPhase T := by
  have hl : 0<l := by
    have D : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨a,A⟩ := D
    omega
  constructor
  · rintro ⟨w,W⟩
    have N : w≠[] := by
      rintro rfl
      have E := congrFun W (Pos.finish : Pos l d m)
      change true=T .finish at E
      rw [TC.1] at E
      contradiction
    have gL : g∣l+1 := gdef ▸ Nat.gcd_dvd_left _ _
    have gp : g∣P.pivot.val := gdef ▸ Nat.gcd_dvd_right _ _
    exact ⟨W ▸ reached_has_every_coset_hole P g gL gp perm w N,W ▸ reachable_has_local_phase hl P w N⟩
  · intro H
    obtain ⟨w,_,W,_⟩ := (fixed_coset_odd_capped P g gdef perm odd oddImage q2 D4 hd m0 T ⟨TC,H⟩).actual_prefix_word
    exact ⟨w,W⟩

theorem fixed_coset_phase_exact (P : Spec l d) (g : Nat)
    (gdef : g=(l+1).gcd P.pivot.val) (perm : PermutesLongCosets P g)
    (odd : P.pivot.val%2=1) (oddImage : OddPivotImage P)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (E : (b*2)*g=l+1) (SE : d+1=(e+1)*2) (ev : Even (e+1)) :
    Nat.card (Residuals (reverseLang (accepts (machine P m))))=
      1+2^m * ((2^(b*2)-1)^g * 2^(2*(e+1)) -
        ((2^(b*2)-1)^g * 4 + 2*((2^b-1)^g * ((2^(e+1)-2)*2)))) := by
  classical
  have D4 : 4∣d+1 := by obtain ⟨a,A⟩ := ev; exact ⟨a,by omega⟩
  obtain ⟨g',s,c,g'def,_,_,_,godd,_,_,_⟩ := pivot_gcd_reduction_parameters P q2 odd
  have eq : g'=g := g'def.trans gdef.symm
  clear g'def
  subst g'
  have hl : 0<l := by
    have D : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨a,A⟩ := D
    omega
  have A (X : Reached (machine P m)) (ne : X.val≠(machine P m).final) :
      CoreOnly X.val ∧ AllLongCosetsHaveHole g X.val ∧ HasLocalPhase X.val := by
    obtain ⟨w,W⟩ := X.prop
    have N : w≠[] := by rintro rfl; exact ne W.symm
    have TC := W ▸ nonempty_reverse_core P w N
    exact ⟨TC,(fixed_coset_odd_hit_iff P g gdef perm odd oddImage q2 D4 hd m0 X.val TC).mp ⟨w,W⟩⟩
  let map (X : Reached (machine P m)) : Unit ⊕ JointCore l d m g :=
    if H : X.val=(machine P m).final then .inl () else .inr ⟨X.val,A X H⟩
  have bij : Function.Bijective map := by
    constructor
    · intro X Y H
      apply Subtype.ext
      by_cases x : X.val=(machine P m).final <;> by_cases y : Y.val=(machine P m).final
      · exact x.trans y.symm
      · simp [map,x,y] at H
      · simp [map,x,y] at H
      · simpa [map,x,y] using H
    · rintro (⟨⟩|X)
      · exact ⟨⟨_,⟨[],rfl⟩⟩,by simp [map]⟩
      · have H := (fixed_coset_odd_hit_iff P g gdef perm odd oddImage q2 D4 hd m0 X.val X.prop.1).mpr X.prop.2
        let Y : Reached (machine P m) := ⟨X.val,H⟩
        have N : Y.val≠(machine P m).final := by
          intro K
          have Z := congrFun K (Pos.finish : Pos l d m)
          change X.val .finish=true at Z
          rw [X.prop.1.1] at Z
          contradiction
        exact ⟨Y,by simp [map,N,Y]⟩
  let R := reverseResiduals P m hd
  let rr : Reached (machine P m) ≃ Residuals (reverseLang (accepts (machine P m))) :=
    ⟨R.toFun,R.invFun,R.left_inv,R.right_inv⟩
  rw [←Nat.card_congr rr,Nat.card_congr (Equiv.ofBijective _ bij),Nat.card_sum,
    jointCore_count E SE godd q2 ev]
  simp

theorem threeNonGen_joint_exact :
    Nat.card (Residuals (reverseLang (accepts (machine threeNonGen 1))))=13497 := by
  have p : FixesLongCosets threeNonGen 3 := by intro x; rfl
  have R := fixed_coset_phase_exact (b:=1) (e:=3) (m:=1) threeNonGen 3 (by decide)
    p.permutes (by decide) (by unfold OddPivotImage; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact R.trans (by decide)

/-- Nonidentity example: exchange entire blocks 1 and 2 modulo 3,
while retaining the odd pivot image in the zero block. -/
def exchangingCosetSpec : Spec 5 7 :=
  let π : Equiv.Perm (Fin 6) := (Equiv.swap 1 2).trans (Equiv.swap 4 5)
  ⟨3,by decide,⟨π,π.symm,π.left_inv,π.right_inv⟩,by decide⟩

theorem exchangingCoset_not_fixed : ¬ FixesLongCosets exchangingCosetSpec 3 := by
  intro H
  have B := H (1:L 5)
  change 2=1 at B
  contradiction

theorem exchangingCoset_exact :
    Nat.card (Residuals (reverseLang (accepts (machine exchangingCosetSpec 1))))=13497 := by
  have C : PermutesLongCosets exchangingCosetSpec 3 := by unfold PermutesLongCosets; decide
  have R := fixed_coset_phase_exact (b:=1) (e:=3) (m:=1) exchangingCosetSpec 3
    (by decide) C (by decide) (by unfold OddPivotImage; decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact R.trans (by decide)

end ReversalFormal.GeneralGates
