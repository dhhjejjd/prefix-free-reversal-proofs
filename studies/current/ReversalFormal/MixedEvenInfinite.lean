import ReversalFormal.EvenPhaseFactor

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj)

private theorem long_mod_of_turn {l d : ℕ} (x : L l) (k : Nat) :
    (turn x k).val ≡ x.val+k [MOD q l d] := by
  change ((x.val+k)%(l+1))%q l d=(x.val+k)%q l d
  exact Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (l+1) (d+1))

private theorem short_mod_of_turn {l d : ℕ} (x : S d) (k : Nat) :
    (turn x k).val ≡ x.val+k [MOD q l d] :=
  short_step_mod (l:=l) x k

/-- An infinite obstruction for mixed even phases. It already works with
identity long rearrangement, not just a twisted long permutation. -/
theorem mixed_identity_two_step_obstruction {l d : ℕ} (hl : 0<l)
    (q3 : 3≤q l d) (tau1 : tau d=1) (r : Fin (q l d))
    (T : Mask (Pos l d m))
    (hole : ∃ x : L l, T (.long x)=false)
    (only : ∀ x : L l, T (.long x)=false → x.val≡r.val [MOD q l d])
    (no00 : ∀ x : S d, x.val≡r.val [MOD q l d] → T (.short x)=false →
      T (.short (turn x (q l d)))=true)
    (some11 : ∃ x : S d, x.val≡r.val [MOD q l d] ∧
      T (.short x)=true ∧ T (.short (turn x (q l d)))=true)
    (prevAlt : ∀ x : S d, (x.val+1)≡r.val [MOD q l d] →
      T (.short x)≠T (.short (turn x (q l d)))) :
    HasLocalPhase T ∧ ¬Hit (standardSpec l d hl) m T := by
  classical
  let P := standardSpec l d hl
  obtain ⟨h,H⟩ := hole
  obtain ⟨j,jr,j0,j1⟩ := some11
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 ((only h H).trans jr.symm)
  have jk : turn (dup l d) k=turn j (q l d) := by rw [turn_plus_comm,sj]
  refine ⟨⟨k,by unfold bothPhase; rw [lh,sj,jk]; exact ⟨H,j0.trans j1.symm⟩⟩,?_⟩
  rintro ⟨w,W⟩
  have nw : w≠[] := by
    rintro rfl
    have E := congrFun W (.short j)
    change false=T (.short j) at E
    rw [j0] at E
    contradiction
  rcases general_last_gate P w nw with E|⟨v,E⟩|⟨Y,v,bw,hw,Yeq,E⟩
  · have J := congrFun (W.symm.trans E) (.short j)
    rw [j0] at J
    contradiction
  · have J := congrFun (W.symm.trans E) (.short j)
    have falseR : rotated (CoprimeThree.single (.long 0)) v (.short j : Pos l d m)=false := by
      simp [rotated,coreTurn,CoprimeThree.single]
    rw [j0,falseR] at J
    contradiction
  have Yc := Yeq.symm ▸ (nonempty_reverse_core P bw hw : CoreOnly _)
  have good := Yeq.symm ▸ reachable_has_local_phase hl P bw hw
  let B := pre (machine P m) false Y
  have target : T=rotated B v := W.symm.trans E
  have el : Function.Surjective (fun x : L l => turn x v) :=
    Finite.surjective_of_injective (fun _ _ E => CoprimeThree.turn_inj _ E)
  have es : Function.Surjective (fun x : S d => turn x v) :=
    Finite.surjective_of_injective (fun _ _ E => CoprimeThree.turn_inj _ E)
  have xL (x : L l) : T (.long x)=B (.long (turn x v)) := congrFun target (.long x)
  have xS (x : S d) : T (.short x)=B (.short (turn x v)) := congrFun target (.short x)
  have B0 : B (.long (0:L l))=false := by
    change Y (gate P (.long 0))=false
    simpa [gate] using Yc.1
  obtain ⟨u,U⟩ := el 0
  change turn u v=0 at U
  have u0 : T (.long u)=false := by rw [xL,U,B0]
  have uR := only u u0
  have rV : (r.val+v)≡0 [MOD q l d] := by
    have C := long_mod_of_turn (d:=d) u v
    rw [U,Fin.val_zero] at C
    exact (uR.add_right v).symm.trans C.symm
  have longB (z : L l) (z0 : B (.long z)=false) : z.val≡0 [MOD q l d] := by
    obtain ⟨x,X⟩ := el z
    change turn x v=z at X
    have tx : T (.long x)=false := by rwa [xL,X]
    have R := only x tx
    have V := long_mod_of_turn (d:=d) x v
    rw [X] at V
    exact V.trans ((R.add_right v).trans rV)
  obtain ⟨s,S0⟩ := es 0
  change turn s v=0 at S0
  have sR : s.val≡r.val [MOD q l d] := by
    apply Nat.ModEq.add_right_cancel' v
    have V := short_mod_of_turn (l:=l) s v
    rw [S0,Fin.val_zero] at V
    exact V.symm.trans rV.symm
  have Bs : B (.short 0)=B (.short (dup l d)) := duplicated_short_equal P Y
  have Ttie : T (.short s)=T (.short (turn s (q l d))) := by
    rw [xS,xS,S0,turn_plus_comm (d:=d) s (q l d) v,S0]
    exact Bs
  have ts : T (.short s)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro X
    have K := no00 s sR X
    rw [←Ttie,X] at K
    contradiction
  have pivot_one : Y (.long (P.pivot))=true := by
    have J := xS s
    rw [S0,ts] at J
    change true=Y (gate P (.short 0)) at J
    simpa [gate,P,standardSpec] using J.symm
  have longY (z : L l) (z0 : Y (.long z)=false) : z.val≡0 [MOD q l d] := by
    by_cases Z : z=0
    · subst z; exact Nat.ModEq.rfl
    have zp : z≠P.pivot := fun E => by rw [E,pivot_one] at z0; contradiction
    have G : B (.long z)=Y (.long z) := by
      change Y (gate P (.long z))=_
      rw [gate,if_neg Z,if_neg zp]
      rfl
    exact longB z (G.trans z0)
  have reg (z : S d) (Z : (z.val+1)≡0 [MOD q l d]) :
      B (.short z)=Y (.short (turn z 1)) := by
    have q1 : q l d≠1 := by omega
    have oq : offset l d=1 := by simp [offset,q1]
    have dlarge : 2<d+1 := by
      have k : q l d≤d+1 := Nat.le_of_dvd (by omega : 0<d+1) (Nat.gcd_dvd_right (l+1) (d+1))
      omega
    have neq0 : z≠0 := by
      intro H
      subst z
      have E : (1:Nat)≡0 [MOD q l d] := by simpa using Z
      unfold Nat.ModEq at E
      simp [Nat.mod_eq_of_lt (show 1<q l d by omega)] at E
    have neqd : z≠dup l d := by
      intro H
      have zc : z.val≡0 [MOD q l d] := by
        rw [H]
        exact (short_step_same_phase (l:=l) (0:S d)).trans (Nat.zero_mod _)
      have one : (1:Nat)≡0 [MOD q l d] := by
        have Z' : (z.val+1)≡(z.val+0) [MOD q l d] := Z.trans (by simpa using zc.symm)
        exact Nat.ModEq.add_left_cancel' z.val Z'
      unfold Nat.ModEq at one
      simp [Nat.mod_eq_of_lt (show 1<q l d by omega)] at one
    have neqs : z≠splice l d := by
      intro H
      rw [H] at Z
      change ((turn (0:S d) (offset l d)).val+1)≡0 [MOD q l d] at Z
      rw [oq] at Z
      have V : (turn (0:S d) 1).val=1 := by simp [turn,Nat.mod_eq_of_lt (show 1<d+1 by omega)]
      rw [V] at Z
      have Z' : (2:Nat)≡0 [MOD q l d] := Z
      unfold Nat.ModEq at Z'
      simp [Nat.mod_eq_of_lt (show 2<q l d by omega)] at Z'
    change Y (gate P (.short z))=_
    rw [gate,if_neg (fun E => E.elim neq0 neqd),if_neg neqs,tau1]
  obtain ⟨i,I0,J⟩ := good
  have Im : (turn (0:L l) i).val≡0 [MOD q l d] := longY _ I0
  have Is : (turn (0:S d) i).val≡0 [MOD q l d] := by
    have Vi := long_mod_of_turn (d:=d) (0:L l) i
    exact (short_mod_of_turn (l:=l) (0:S d) i).trans (Vi.symm.trans Im)
  let s0 : S d := turn 0 i
  have step1 : Function.Surjective (fun x : S d => turn x 1) :=
    Finite.surjective_of_injective (fun _ _ E => CoprimeThree.turn_inj _ E)
  obtain ⟨s',S'⟩ := step1 s0
  change turn s' 1=s0 at S'
  have Sp : (s'.val+1)≡0 [MOD q l d] := by
    have E := short_mod_of_turn (l:=l) s' 1
    rw [S'] at E
    exact E.symm.trans Is
  obtain ⟨z,Z⟩ := es s'
  change turn z v=s' at Z
  have zR : (z.val+1)≡r.val [MOD q l d] := by
    apply Nat.ModEq.add_right_cancel' v
    have H := short_mod_of_turn (l:=l) z v
    rw [Z] at H
    have E := (H.symm.add_right 1).trans Sp
    rw [show z.val+1+v=z.val+v+1 by omega]
    exact E.trans rV.symm
  have S'next : turn (turn s' (q l d)) 1=turn s0 (q l d) := by rw [turn_plus_comm,S']
  have SpNext : ((turn s' (q l d)).val+1)≡0 [MOD q l d] := by
    have E := short_mod_of_turn (l:=l) (turn s' (q l d)) 1
    rw [S'next] at E
    exact E.symm.trans (short_step_same_phase (l:=l) s0 |>.trans Is)
  apply prevAlt z zR
  rw [xS,xS,Z,turn_plus_comm (d:=d) z (q l d) v,Z,reg s' Sp,reg _ SpNext,S',S'next,
    ←turn_plus_comm (d:=d) 0 (q l d) i]
  exact J


def mixedFamilyTarget (s m : ℕ) : Mask (Pos (3*s-1) (4*s-1) m) := fun
  | .long z => decide (z.val≠0)
  | .short z => if z.val%s=0 then true else if (z.val+1)%s=0 then decide (z.val%2=0) else false
  | _ => false

/-- A concrete infinite set of parameter choices satisfying the obstruction.
Long length is 3s and short length is 4s, for every odd s≥3. -/
theorem mixed_odd_index_family (s m : ℕ) (s3 : 3≤s) (odd : Odd s) :
    let l := 3*s-1
    let d := 4*s-1
    HasLocalPhase (mixedFamilyTarget s m) ∧
      ¬Hit (standardSpec l d (by dsimp [l]; omega)) m (mixedFamilyTarget s m) := by
  dsimp only
  let l := 3*s-1
  let d := 4*s-1
  have el : l+1=3*s := by omega
  have ed : d+1=4*s := by omega
  have eq : q l d=s := by
    unfold q
    rw [el,ed,show (4:ℕ)*s=s*4 by omega]
    have H : Nat.gcd (3*s) (4*s)=Nat.gcd 3 4*s := Nat.gcd_mul_right 3 s 4
    have E : (4:ℕ)*s=s*4 := by omega
    rw [E] at H
    exact H.trans (by simp)
  have t1 : tau d=1 := by unfold tau; rw [ed]; split <;> omega
  let r : Fin (q l d) := ⟨0,by rw [eq]; omega⟩
  apply mixed_identity_two_step_obstruction (l:=l) (d:=d) (by dsimp [l]; omega)
    (by rw [eq]; exact s3) t1 r
  · exact ⟨0,by simp [mixedFamilyTarget]⟩
  · intro x H
    change decide (x.val≠0)=false at H
    have V : x.val=0 := by simpa only [decide_eq_false_iff_not,not_not] using H
    change x.val%q l d=0%q l d
    rw [V]
  · intro x H E
    change x.val%q l d=0%q l d at H
    rw [eq,Nat.zero_mod] at H
    simp [mixedFamilyTarget,H] at E
  · refine ⟨0,by change 0%q l d=0%q l d; rfl,by simp [mixedFamilyTarget],?_⟩
    have E : (turn (0:S d) (q l d)).val%s=0 := by
      have H := short_step_same_phase (l:=l) (0:S d)
      rw [eq]
      simpa only [eq,Fin.val_zero,Nat.zero_mod] using H
    simp [mixedFamilyTarget,E]
  · intro x H
    change (x.val+1)%q l d=0%q l d at H
    rw [eq,Nat.zero_mod] at H
    let y := turn x (q l d)
    have yphase : y.val%s=x.val%s := by
      have E := short_step_same_phase (l:=l) x
      unfold y
      rw [eq]
      simpa only [eq] using E
    have one_lt : 1<s := by omega
    have xp : x.val%s≠0 := by
      intro E
      have G := Nat.mod_add_mod x.val s 1
      rw [E,zero_add,H,Nat.mod_eq_of_lt one_lt] at G
      contradiction
    have yp : y.val%s≠0 := yphase ▸ xp
    have next : (y.val+1)%s=0 := by
      rw [←Nat.mod_add_mod y.val s 1,yphase,Nat.mod_add_mod,H]
    have flip : y.val%2=(x.val+s)%2 := by
      change ((x.val+q l d)%(d+1))%2=_
      rw [eq]
      have K : 2∣d+1 := by rw [ed]; exact ⟨2*s,by omega⟩
      exact Nat.mod_mod_of_dvd _ K
    obtain ⟨u,U⟩ := odd
    have dif : ¬((x.val%2=0) ↔ (y.val%2=0)) := by omega
    change (mixedFamilyTarget s m) (.short x)≠(mixedFamilyTarget s m) (.short y)
    simp only [mixedFamilyTarget,if_neg xp,if_neg yp,if_pos H,if_pos next]
    intro E
    apply dif
    simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.1 E)

end ReversalFormal.GeneralGates
