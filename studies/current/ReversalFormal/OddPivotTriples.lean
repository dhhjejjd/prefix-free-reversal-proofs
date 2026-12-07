import ReversalFormal.OddPivotBasic

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero turn_start)
open ReversalFormal.TopBand (bitCount)

theorem row_twist_at (P : Spec l d) (T : Mask (Pos l d m)) (k : Nat) (h : L l)
    (j : S d) (m0 : 0<m) (s n : Nat) (hs : s+2<d+1) (hn : n<d+1) (b : Bool) :
    row (twistedInverse P T k h (turn j s) false b) (turn j n)=
      if n=s then T (.long (turn h 1)) else if n=s+2 then b else
      if n=s+1 then tailBit T m0 else row T (turn j n) := by
  have inj (a b : Nat) (A : a<d+1) (B : b<d+1) :
      turn j a=turn j b ↔ a=b := by
    constructor
    · intro E
      have F : turn (turn (0:S d) a) j.val=turn (turn (0:S d) b) j.val := by
        rw [turn_plus_comm,turn_plus_comm (a:=b),turn_start]
        exact E
      have O := congrArg Fin.val (turn_inj _ F)
      change (0+a)%(d+1)=(0+b)%(d+1) at O
      simpa [Nat.mod_eq_of_lt A,Nat.mod_eq_of_lt B] using O
    · exact congrArg (turn j)
  rw [twisted_short_eq]
  simp [row,swapInverse,turn_add,inj n s hn (by omega),inj n (s+1) hn (by omega),
    inj n (s+2) hn (by omega),m0,tailBit]

theorem odd_pivot_triples_double_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (j : S d) (e : Bool)
    (A : ∀ n : Nat, (n=0 ∨ n=2 ∨ n=4) → row T (turn j n)=false)
    (B : ∀ n : Nat, (n=1 ∨ n=3 ∨ n=5) → row T (turn j n)=e)
    (hole : ∃ x : L l, T (.long x)=false)
    (two : ∃ x y : L l, x≠y ∧ T (.long x)=true ∧ T (.long y)=true) :
    ∃ Y X, CappedBackStep P T Y ∧ CappedBackStep P Y X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential Y+1=canonicalPotential T ∧ canonicalPotential X+1=canonicalPotential Y := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have bg : 5<d+1 := by omega
  have pa (n : Nat) (N : n%2=0) : Same (turn j n) j := by
    change (turn j n).val%2=j.val%2
    rw [mod_turn _ _ evD]
    omega
  have pb (n : Nat) (N : n%2=1) : Same (turn j n) (turn j 1) := by
    change (turn j n).val%2=(turn j 1).val%2
    rw [mod_turn _ _ evD,mod_turn _ _ evD]
    omega
  have prepare (h : L l) (s : Nat) (bs : s≤3) (P : h.val%2=(turn j s).val%2)
      (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=true)
      (tie : row T (turn j s)=row T (turn j (s+2))) :
      ∃ k, k≤Nat.lcm (l+1) (d+1) ∧ (turn 0 k:L l)=h ∧
      let Y := twistedInverse ‹Spec l d› T k h (turn j s) false false
      CappedBackStep ‹Spec l d› T Y ∧ canonicalPotential Y+1=canonicalPotential T ∧
        (∃ x : L l, Y (.long x)=false) ∧ (∃ x : L l, Y (.long x)=true) := by
    have H : h.val≡(turn j s).val [MOD q l d] := by rw [q2]; exact P
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h (turn j s)).1 H
    have K' : k≤Nat.lcm (l+1) (d+1) := by omega
    have A' := twistedInverse_actual ‹Spec l d› pivot q2 hd T C h (turn j s) k K' lh sj h0
      (by rw [turn_add]; exact tie) false false
    have W := A'.2
    simp [bitCount,h1] at W
    obtain ⟨x,y,xy,X,Y⟩ := two
    have old : ∃ x : L l, x≠h ∧ x≠turn h 1 ∧ T (.long x)=true := by
      by_cases J : x=turn h 1
      · exact ⟨y,fun F => by rw [F,h0] at Y; contradiction,fun E => xy (J.trans E.symm),Y⟩
      · exact ⟨x,fun F => by rw [F,h0] at X; contradiction,J,X⟩
    obtain ⟨a,a0,a1,aX⟩ := old
    exact ⟨k,K',lh,A'.1,W.symm,⟨_,twist_free_hole ‹Spec l d› T h (turn j s) k K' lh false⟩,
      ⟨_,twist_occupied_survives ‹Spec l d› T h (turn j s) k false a a0 a1 aX⟩⟩
  have finish (Y : Mask (Pos l d m)) (S : CappedBackStep P T Y)
      (R : canonicalPotential Y+1=canonicalPotential T) (F : AlignedLongBoundary Y)
      (YC : CoreOnly Y) :
      ∃ Y X, CappedBackStep P T Y ∧ CappedBackStep P Y X ∧ CoreOnly X ∧ HasLocalPhase X ∧
        canonicalPotential Y+1=canonicalPotential T ∧ canonicalPotential X+1=canonicalPotential Y := by
    obtain ⟨X,W,XC,XL,E⟩ := odd_pivot_aligned_descent P odd pivot q2 D4 hd m0 Y YC F
    exact ⟨Y,X,S,W,XC,XL,R,E⟩
  by_cases first : ∃ h : L l, h.val%2=j.val%2 ∧ T (.long h)=false ∧ T (.long (turn h 1))=true
  · obtain ⟨h,H,h0,h1⟩ := first
    have J : h.val%2=(turn j 0).val%2 := by simpa using H
    obtain ⟨k,_,_,S,R,Yh,Yo⟩ := prepare h 0 (by omega) J h0 h1 (by
      exact (A 0 (by simp)).trans (A 2 (by simp)).symm)
    let Y := twistedInverse P T k h (turn j 0) false false
    have Y2 : row Y (turn j 2)=false := by
      dsimp only [Y]
      rw [row_twist_at P T k h j m0 0 2 (by omega) (by omega) false]
      rfl
    have Y4 : row Y (turn j 4)=false := by
      dsimp only [Y]
      rw [row_twist_at P T k h j m0 0 4 (by omega) (by omega) false]
      simpa using A 4 (by simp)
    have Y3 : row Y (turn j 3)=e := by
      dsimp only [Y]
      rw [row_twist_at P T k h j m0 0 3 (by omega) (by omega) false]
      simpa using B 3 (by simp)
    have Y5 : row Y (turn j 5)=e := by
      dsimp only [Y]
      rw [row_twist_at P T k h j m0 0 5 (by omega) (by omega) false]
      simpa using B 5 (by simp)
    have F := both_ties_make_boundary Y evD (turn j 2) (turn j 2) rfl
      (by rw [turn_add]; exact Y2.trans Y4.symm)
      (by rw [turn_add,turn_add]; exact Y3.trans Y5.symm) Yh Yo
    exact finish Y S R F ⟨rfl,rfl⟩
  · obtain ⟨h,h0,h1⟩ := boundary_cycle_exists T hole (by obtain ⟨x,_,_,X,_⟩ := two; exact ⟨x,X⟩)
    have H : h.val%2=(turn j 1).val%2 := by
      have N : h.val%2≠j.val%2 := fun E => first ⟨h,E,h0,h1⟩
      rw [mod_turn _ _ evD]
      omega
    have H3 : h.val%2=(turn j 3).val%2 := H.trans (pb 3 (by decide)).symm
    have S3 : row T (turn j 3)=row T (turn j (3+2)) :=
      (B 3 (by simp)).trans (B 5 (by simp)).symm
    obtain ⟨k,K,lh,S,R,Yh,Yo⟩ := prepare h 3 (by omega) H3 h0 h1 S3
    let Y := twistedInverse P T k h (turn j 3) false false
    have Y0 : row Y j=false := by
      dsimp only [Y]
      have E := row_twist_at P T k h j m0 3 0 (by omega) (by omega) false
      simpa [turn_zero] using E.trans (A 0 (by simp))
    have Y2 : row Y (turn j 2)=false := by
      dsimp only [Y]
      rw [row_twist_at P T k h j m0 3 2 (by omega) (by omega) false]
      simpa using A 2 (by simp)
    by_cases c : e=true
    · have Y1 : row Y (turn j 1)=true := by
        dsimp only [Y]
        rw [row_twist_at P T k h j m0 3 1 (by omega) (by omega) false]
        simpa [c] using B 1 (by simp)
      have Y3 : row Y (turn j 3)=true := by
        dsimp only [Y]
        rw [row_twist_at P T k h j m0 3 3 (by omega) (by omega) false]
        simp [h1]
      have F := both_ties_make_boundary Y evD j j rfl (Y0.trans Y2.symm)
        (by rw [turn_add]; exact Y1.trans Y3.symm) Yh Yo
      exact finish Y S R F ⟨rfl,rfl⟩
    · have es : e=false := Bool.eq_false_iff.2 c
      obtain ⟨x,x0,x1⟩ := boundary_cycle_exists Y Yh Yo
      by_cases phase : x.val%2=j.val%2
      · exact finish Y S R ⟨x,j,phase,x0,x1,Y0.trans Y2.symm⟩ ⟨rfl,rfl⟩
      · have phase' : x.val%2=(turn j 3).val%2 := by
          rw [mod_turn _ _ evD]
          omega
        have S1 : row T (turn j 1)=row T (turn j (1+2)) :=
          (B 1 (by simp)).trans (B 3 (by simp)).symm
        obtain ⟨v,V,lv,F,R',_,_⟩ := prepare h 1 (by omega) H h0 h1 S1
        let U := twistedInverse P T v h (turn j 1) false false
        have E (n : L l) : Y (.long n)=U (.long n) :=
          twist_same_long P T h (turn j 3) (turn j 1) k v K V lh lv
            ((B 3 (by simp)).trans (B 1 (by simp)).symm) false false n
        have U3 : row U (turn j 3)=false := by
          dsimp only [U]
          rw [row_twist_at P T v h j m0 1 3 (by omega) (by omega) false]
          rfl
        have U5 : row U (turn j 5)=false := by
          dsimp only [U]
          rw [row_twist_at P T v h j m0 1 5 (by omega) (by omega) false]
          simpa [es] using B 5 (by simp)
        exact finish U F R' ⟨x,turn j 3,phase',(E x).symm ▸ x0,(E (turn x 1)).symm ▸ x1,
          by rw [turn_add]; exact U3.trans U5.symm⟩ ⟨rfl,rfl⟩

end ReversalFormal.GeneralGates
