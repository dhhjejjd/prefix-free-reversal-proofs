import ReversalFormal.OddPivotTriples

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_zero)
open ReversalFormal.TopBand (bitCount)

theorem odd_pivot_borrow (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d) (e : Bool)
    (par : h.val%2=j.val%2) (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (j4 : row T (turn j 4)=true)
    (j1 : row T (turn j 1)=e) (j5 : row T (turn j 5)=e)
    (chain : ∀ x : Fin m, T (.chain x)=e) (nonempty : ∃ x : L l, T (.long x)=true) :
    LowerResult P T := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have hl : 0<l := by obtain ⟨a,A⟩ := evL; omega
  have pp : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pp
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let H := capturedLong P k
  have PH : H.val%2=j.val%2 := (capturedLong_phase P odd q2 h k lh).trans par
  let W := twistedInverse P T k h j false false
  have W0 : W (.long H)=false := (twist_capture_bit P pivot T h j hl k K' lh false).trans j0
  by_cases W1 : W (.long (turn H 1))=true
  · obtain ⟨D,F⟩ := twistedInverse_actual P pivot q2 hd T C h j k K' lh sj h0
      (j0.trans j2.symm) false false
    have E : canonicalPotential W=canonicalPotential T := by simpa [bitCount,h1] using F.symm
    have WL : AlignedLongBoundary W := ⟨H,j,PH,W0,W1,keep_active_tie T h j h1 D4⟩
    obtain ⟨X,R,XC,XL,N⟩ := odd_pivot_aligned_descent P odd pivot q2 D4 hd m0 W ⟨rfl,rfl⟩ WL
    exact ⟨X,XC,XL,N.trans E,BackStep.trans P D.1 R.1,
      fun cap U S => D.2 cap (by omega) (R.2 cap (by omega) S)⟩
  · let Y := twistedInverse P T k h j false true
    obtain ⟨DY,FY⟩ := twistedInverse_actual P pivot q2 hd T C h j k K' lh sj h0
      (j0.trans j2.symm) false true
    have EY : canonicalPotential Y=canonicalPotential T+1 := by simpa [bitCount,h1] using FY.symm
    have Y0 : Y (.long H)=false := (twist_capture_bit P pivot T h j hl k K' lh true).trans j0
    have Y1 : Y (.long (turn H 1))=false := by
      have E := twist_same_long P T h j j k k K' K' lh lh rfl true false (turn H 1)
      exact E.trans (Bool.eq_false_iff.2 W1)
    have yo := twist_preserves_some_occupied P T h j k true h0 h1 nonempty
    let u := turn j 2
    have P2 : H.val%2=u.val%2 := PH.trans (same_step j evD).symm
    have pa : H.val≡u.val [MOD q l d] := by rw [q2]; exact P2
    obtain ⟨v,V,lv,sv⟩ := (phase_iff H u).1 pa
    have V' : v≤Nat.lcm (l+1) (d+1) := by omega
    have AT (n : Nat) (N : n<d+1) : row Y (turn j n)=
        if n=0 then false else if n=2 then true else if n=1 then e else row T (turn j n) := by
      have K := row_twist_at P T k h j m0 0 n (by omega) N true
      rw [turn_zero] at K
      have te : tailBit T m0=e := chain _
      simpa [h1,te] using K
    have yc (x : Fin m) : Y (.chain x)=e := by
      change (if G : x.val=0 then T (.short (turn j 1))
        else T (.chain ⟨x.val-1,by have := x.isLt; omega⟩))=e
      split
      · exact j1
      · exact chain _
    have y2 : row Y u=true := by rw [AT 2 (by omega)]; simp
    have y4 : row Y (turn u 2)=true := by rw [turn_add,AT 4 (by omega)]; simpa using j4
    let Z := twistedInverse P Y v H u false false
    obtain ⟨DZ,FZ⟩ := twistedInverse_actual P pivot q2 hd Y ⟨rfl,rfl⟩ H u v V' lv sv Y0
      (y2.trans y4.symm) false false
    have EZ : canonicalPotential Z=canonicalPotential Y := by simpa [bitCount,Y1] using FZ.symm
    have zhole : ∃ x : L l, Z (.long x)=false := ⟨_,twist_free_hole P Y H u v V' lv false⟩
    have ztwo : ∃ x y : L l, x≠y ∧ Z (.long x)=true ∧ Z (.long y)=true := by
      obtain ⟨x,X⟩ := yo
      change Y (.long x)=true at X
      have q0 : x≠H := fun E => by rw [E,Y0] at X; contradiction
      have q1 : x≠turn H 1 := fun E => by rw [E,Y1] at X; contradiction
      refine ⟨(longPullEquiv P v).symm x,capturedLong P v,?_,
        twist_occupied_survives P Y H u v false x q0 q1 X,
        (twist_capture_bit P pivot Y H u hl v V' lv false).trans y2⟩
      intro F
      have E := congrArg (longPullEquiv P v) F
      rw [Equiv.apply_symm_apply,pull_at_capture P pivot H v V' lv] at E
      exact q1 E
    have AZ (n : Nat) (N : n<d+1) : row Z (turn j n)=
        if n=2 then false else if n=4 then false else if n=3 then e else row Y (turn j n) := by
      have K := row_twist_at P Y v H j m0 2 n (by omega) N false
      have te : tailBit Y m0=e := yc _
      simpa [Y1,te] using K
    have a (n : Nat) (N : n=0 ∨ n=2 ∨ n=4) : row Z (turn j n)=false := by
      rcases N with rfl|rfl|rfl
      · rw [AZ 0 (by omega),AT 0 (by omega)]; simp
      · rw [AZ 2 (by omega)]; simp
      · rw [AZ 4 (by omega)]; simp
    have b (n : Nat) (N : n=1 ∨ n=3 ∨ n=5) : row Z (turn j n)=e := by
      rcases N with rfl|rfl|rfl
      · rw [AZ 1 (by omega),AT 1 (by omega)]; simp
      · rw [AZ 3 (by omega)]; simp
      · rw [AZ 5 (by omega),AT 5 (by omega)]; simpa using j5
    obtain ⟨U,X,B₁,B₂,XC,XL,EU,EX⟩ := odd_pivot_triples_double_descent P odd pivot q2 D4 hd m0
      Z ⟨rfl,rfl⟩ j e a b zhole ztwo
    exact ⟨X,XC,XL,by omega,BackStep.trans P DY.1 (BackStep.trans P DZ.1 (BackStep.trans P B₁.1 B₂.1)),
      fun cap S R => DY.2 cap (by omega) (DZ.2 cap (by omega) (B₁.2 cap (by omega) (B₂.2 cap (by omega) R)))⟩

end ReversalFormal.GeneralGates
