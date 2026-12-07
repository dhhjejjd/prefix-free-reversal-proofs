import ReversalFormal.SeparatedExitCopy

namespace ReversalFormal.SeparatedExitCopy
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_start turn_period turn_inj pp)
open ReversalFormal.GeneralGates (shift_to)

def CoreHit (l g : Nat) (T : Mask (Core l)) : Prop :=
  ∃ w : Word, play (machine l g) (machine l g).final w=lift T

theorem hit_spin (l g : Nat) (T : Mask (Core l)) (H : CoreHit l g T) (k : Nat) :
    CoreHit l g (spin T k) := by
  obtain ⟨w,W⟩ := H
  exact ⟨w++pp k,by rw [play_append,W,play_spin]⟩

theorem hit_gate (l g : Nat) (T : Mask (Core l)) (H : CoreHit l g T) :
    CoreHit l g (localGate g 0 (exit l) T) := by
  obtain ⟨w,W⟩ := H
  exact ⟨w++[false],by rw [play_append,W]; exact play_gate l g T⟩

theorem turn_preimage (x : Core l) (k : Nat) (K : k≤l+1) :
    turn (turn x (l+1-k)) k=x := by
  rw [turn_add,Nat.sub_add_cancel K,turn_period]

theorem separated_gate_conjugate (l g : Nat) (T : Mask (Core l))
    (H : CoreHit l g T) (k : Nat) (K : k≤l+1) :
    CoreHit l g (localGate g (turn 0 k) (turn (exit l) k) T) := by
  have W := hit_spin l g _ (hit_gate l g _ (hit_spin l g T H k)) (l+1-k)
  have E : spin (localGate g 0 (exit l) (spin T k)) (l+1-k) =
      localGate g (turn 0 k) (turn (exit l) k) T := by
    funext x
    have iff (y : Core l) : turn x (l+1-k)=y ↔ x=turn y k := by
      constructor
      · intro A
        rw [←A,turn_preimage x k K]
      · intro A
        exact turn_inj k (by rw [turn_preimage x k K,A])
    unfold spin localGate
    dsimp only
    have Z : turn (turn (turn x (l+1-k)) g) k=turn x g := by
      calc
        turn (turn (turn x (l+1-k)) g) k = turn (turn x (l+1-k)) (g+k) := turn_add _ _ _
        _ = turn (turn x (l+1-k)) (k+g) := congrArg (turn (turn x (l+1-k))) (Nat.add_comm g k)
        _ = turn (turn (turn x (l+1-k)) k) g := (turn_add _ _ _).symm
        _ = turn x g := by rw [turn_preimage x k K]
    rw [Z,turn_preimage x k K]
    by_cases B : x=turn (exit l) k
    · simp only [if_pos B,if_pos ((iff _).mpr B)]
    · have B' : turn x (l+1-k)≠exit l := fun F => B ((iff _).mp F)
      rw [if_neg B,if_neg B']
      by_cases A : x=turn 0 k
      · simp only [if_pos A,if_pos ((iff _).mpr A)]
      · have A' : turn x (l+1-k)≠0 := fun F => A ((iff _).mp F)
        rw [if_neg A,if_neg A']
  exact E ▸ W

theorem conjugate_gate_separated (l g : Nat) (gp : 2≤g) (lg : 1≤l) (G : g∣l+1) (k : Nat) :
    (turn (0:Core l) k).val%g≠(turn (exit l) k).val%g := by
  have H : (exit l).val=1 := by simp [exit,turn,Nat.mod_eq_of_lt (show 1<l+1 by omega)]
  rw [turn_residue g G,turn_residue g G,Fin.val_zero,H,Nat.zero_add]
  intro E
  have J : (0+k)%g=(1+k)%g := by simpa only [Nat.zero_add] using E
  have K := Nat.ModEq.add_right_cancel' k J
  change 0%g=1%g at K
  simp [Nat.mod_eq_of_lt (show 1<g by omega)] at K

theorem core_single_hit (l g : Nat) (x : Core l) :
    CoreHit l g (fun z => decide (z=x)) := by
  obtain ⟨k,K⟩ := shift_to x (exit l)
  have H : CoreHit l g (fun z => decide (z=exit l)) := ⟨[false],read_final_gate l g⟩
  have E : spin (fun z => decide (z=exit l)) k=(fun z => decide (z=x)) := by
    funext z
    have iff : turn z k=exit l ↔ z=x := ⟨fun e => turn_inj k (e.trans K.symm),
      fun e => e.symm ▸ K⟩
    simp [spin,iff]
  exact E ▸ hit_spin l g _ H k

theorem hit_set_true (l g : Nat) (gp : 2≤g) (lg : 1≤l) (G : g∣l+1)
    (T : Mask (Core l)) (r : Nat) (C : OnBlock g r T) (H : CoreHit l g T)
    (x : Core l) (X : T (turn x g)=true) :
    CoreHit l g (Function.update T x true) := by
  let k := x.val
  have A : turn 0 k=x := turn_start x
  let b := turn (exit l) k
  have B : x.val%g≠b.val%g := by
    have K := conjugate_gate_separated l g gp lg G k
    rwa [A] at K
  have R : x.val%g=r := by
    have H' := C (turn x g) X
    rwa [turn_residue g G,Nat.add_mod_right] at H'
  have Z : T b=false := Bool.eq_false_iff.mpr (fun E => B (R.trans (C b E).symm))
  have bn : b≠x := fun E => B (congrArg (fun y : Core l => y.val%g) E.symm)
  have E : localGate g x b T=Function.update T x true := by
    funext q
    by_cases J : q=b
    · subst q
      simp [localGate,Function.update_of_ne bn,Z]
    · by_cases K : q=x
      · subst q
        simp [localGate,J,X]
      · simp [localGate,J,K,Function.update_of_ne]
  have V := separated_gate_conjugate l g T H k (by have := x.isLt; omega)
  rw [A] at V
  exact E ▸ V

theorem hit_erase (l g : Nat) (gp : 2≤g) (lg : 1≤l) (G : g∣l+1)
    (T : Mask (Core l)) (r : Nat) (C : OnBlock g r T) (H : CoreHit l g T)
    (x : Core l) (X : x.val%g=r) :
    CoreHit l g (Function.update T x false) := by
  obtain ⟨j,J⟩ := shift_to (exit l) x
  let k := j%(l+1)
  have K : k<l+1 := Nat.mod_lt _ (by omega)
  have B : turn (exit l) k=x := by
    rw [←J]
    apply Fin.ext
    change ((exit l).val+j%(l+1))%(l+1)=((exit l).val+j)%(l+1)
    exact Nat.add_mod_mod _ _ _
  let a := turn (0:Core l) k
  have A : a.val%g≠r := by
    have R := conjugate_gate_separated l g gp lg G k
    change a.val%g≠(turn (exit l) k).val%g at R
    rwa [B,X] at R
  have an : a≠x := fun E => A (E.symm ▸ X)
  have Z : T a=false := Bool.eq_false_iff.mpr (fun E => A (C a E))
  have W : T (turn a g)=false := Bool.eq_false_iff.mpr (fun E => by
    have R := C (turn a g) E
    rw [turn_residue g G,Nat.add_mod_right] at R
    exact A R)
  have E : localGate g a x T=Function.update T x false := by
    funext q
    by_cases J : q=x
    · subst q
      simp [localGate]
    · by_cases K : q=a
      · subst q
        simp [localGate,an,Z,W,Function.update_of_ne]
      · simp [localGate,J,K,Function.update_of_ne]
  have V := separated_gate_conjugate l g T H k K.le
  rw [B] at V
  exact E ▸ V

theorem jump_orbit (g m : Nat) (gp : 0<g) (E : l+1=g*m) (a b : Core l)
    (H : a.val%g=b.val%g) :
    ∃ t≤m, turn a (g*(m-t))=b := by
  let r := a.val%g
  let u := a.val/g
  let v := b.val/g
  have U : u<m := (Nat.div_lt_iff_lt_mul gp).mpr (lt_of_lt_of_eq a.isLt (E.trans (Nat.mul_comm g m)))
  have V : v<m := (Nat.div_lt_iff_lt_mul gp).mpr (lt_of_lt_of_eq b.isLt (E.trans (Nat.mul_comm g m)))
  have AV : a.val=r+g*u := (Nat.mod_add_div _ _).symm
  have BV : b.val=r+g*v := by unfold r v; rw [H,Nat.mod_add_div]
  by_cases C : u≤v
  · have R : v-u≤m := (Nat.sub_le _ _).trans V.le
    let t := m-(v-u)
    have Z : m-t=v-u := Nat.sub_sub_self R
    refine ⟨t,Nat.sub_le _ _,Fin.ext ?_⟩
    have K : u+(v-u)=v := Nat.add_sub_of_le C
    have eq : a.val+g*(m-t)=b.val := calc
      _ = (r+g*u)+g*(v-u) := congrArg₂ (·+·) AV (congrArg (g*·) Z)
      _ = r+g*(u+(v-u)) := by rw [Nat.mul_add,Nat.add_assoc]
      _ = b.val := (congrArg (fun z => r+g*z) K).trans BV.symm
    change (a.val+g*(m-t))%(l+1)=b.val
    rw [eq,Nat.mod_eq_of_lt b.isLt]
  · let t := u-v
    have T : t≤m := (Nat.sub_le _ _).trans U.le
    refine ⟨t,T,Fin.ext ?_⟩
    have uk : u+(m-t)=v+m := by
      change u+(m-(u-v))=v+m
      omega
    have eq : a.val+g*(m-t)=b.val+(l+1) := calc
      _ = (r+g*u)+g*(m-t) := congrArg (·+g*(m-t)) AV
      _ = r+g*(u+(m-t)) := by rw [Nat.mul_add,Nat.add_assoc]
      _ = r+g*(v+m) := congrArg (fun z => r+g*z) uk
      _ = b.val+(l+1) := by
        rw [Nat.mul_add,←Nat.add_assoc,←BV]
        exact congrArg (b.val+·) E.symm
    change (a.val+g*(m-t))%(l+1)=b.val
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

theorem hit_whole_coset (l g m : Nat) (gp : 2≤g) (lg : 1≤l) (E : l+1=g*m)
    (a : Core l) :
    CoreHit l g (fun x => decide (x.val%g=a.val%g)) := by
  classical
  let atp (t : Nat) : Core l := turn a (g*(m-t))
  have G : g∣l+1 := ⟨m,E⟩
  have modP (t : Nat) : (atp t).val%g=a.val%g := by
    unfold atp
    rw [turn_residue g G,←Nat.add_mod_mod a.val, Nat.mul_mod_right,Nat.add_zero]
  have Z : atp 0=a := by
    unfold atp
    rw [Nat.sub_zero,←E,turn_period]
  have S (t : Nat) (L : t<m) : turn (atp (t+1)) g=atp t := by
    unfold atp
    rw [turn_add,←Nat.mul_succ,show (m-(t+1)).succ=m-t by omega]
  have construct (t : Nat) (L : t≤m) :
      ∃ T, CoreHit l g T ∧ OnBlock g (a.val%g) T ∧ ∀ i≤t, T (atp i)=true := by
    induction t with
    | zero =>
      refine ⟨fun x => decide (x=a),core_single_hit l g a,?_,?_⟩
      · intro x X
        rw [of_decide_eq_true X]
      · intro i I
        have Er : i=0 := by omega
        simp [Er,Z]
    | succ t ih =>
      obtain ⟨T,V,W,B⟩ := ih (by omega)
      let x := atp (t+1)
      have J : T (turn x g)=true := (S t (by omega)).symm ▸ B t (by omega)
      refine ⟨Function.update T x true,hit_set_true l g gp lg G T _ W V x J,?_,?_⟩
      · intro q h
        by_cases A : q=x
        · exact A.symm ▸ modP (t+1)
        · rw [Function.update_of_ne A] at h
          exact W q h
      · intro i I
        by_cases A : atp i=x
        · simp [A]
        · rw [Function.update_of_ne A]
          apply B
          by_contra! K
          have E : i=t+1 := by omega
          exact A (congrArg atp E)
  obtain ⟨T,H,TC,U⟩ := construct m (by omega)
  have V : T=(fun x => decide (x.val%g=a.val%g)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    refine ⟨TC x,fun C => ?_⟩
    obtain ⟨j,J,M⟩ := jump_orbit g m (by omega) E a x C.symm
    exact M ▸ U j J
  exact V ▸ H

theorem one_block_hit_iff (l g m : Nat) (gp : 2≤g) (lg : 1≤l) (E : l+1=g*m)
    (T : Mask (Core l)) :
    CoreHit l g T ↔ OnOneBlock g T := by
  constructor
  · rintro ⟨w,W⟩
    have N : w≠[] := by
      rintro rfl
      have H := congrFun W (.inr true)
      contradiction
    obtain ⟨U,C,V⟩ := reached_one_block l g (by omega) ⟨m,E⟩ w N
    have Q : U=T := funext (fun x => congrFun (V.symm.trans W) (.inl x))
    exact Q ▸ C
  · rintro ⟨r,R⟩
    classical
    let a : Core l := ⟨r.val,by
      have M : 0<m := by
        by_contra! z
        have L : m=0 := by omega
        simp [L] at E
      have L : g≤g*m := by simpa using Nat.mul_le_mul_left g M
      omega⟩
    have A : a.val%g=r.val := Nat.mod_eq_of_lt r.isLt
    let Full : Mask (Core l) := fun x => decide (x.val%g=r.val)
    have seed : CoreHit l g Full := by
      have H := hit_whole_coset l g m gp lg E a
      simpa [A,Full] using H
    have edit (S : Finset (Core l)) : ∃ U : Mask (Core l), CoreHit l g U ∧
        OnBlock g r.val U ∧ (∀ x∈S, U x=T x) ∧ (∀ x∉S, U x=Full x) := by
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨Full,seed,?_,by simp,by simp⟩
        exact fun x X => of_decide_eq_true X
      | @insert x S N ih =>
        obtain ⟨U,HU,UC,P,Q⟩ := ih
        by_cases h : U x=T x
        · exact ⟨U,HU,UC,fun z Z => (Finset.mem_insert.mp Z).elim (fun H => H.symm ▸ h) (P z),
            fun z Z => Q z (fun v => Z (Finset.mem_insert.mpr (Or.inr v)))⟩
        · have R0 : T x=false := by
            apply Bool.eq_false_iff.mpr
            intro T1
            have X := R x T1
            have U1 : U x=true := (Q x N).trans (by simp [Full,X])
            exact h (U1.trans T1.symm)
          have U1 : U x=true := by
            cases U0 : U x
            · exact (h (U0.trans R0.symm)).elim
            · rfl
          have HW := hit_erase l g gp lg ⟨m,E⟩ U _ UC HU x (UC x U1)
          refine ⟨Function.update U x false,HW,?_,?_,?_⟩
          · intro q hq
            by_cases K : q=x
            · simp [K] at hq
            · exact UC q (by simpa [Function.update_of_ne K] using hq)
          · intro q Hq
            rcases Finset.mem_insert.mp Hq with rfl|V
            · simp [R0]
            · have K : q≠x := fun e => N (e ▸ V)
              rw [Function.update_of_ne K]
              exact P q V
          · intro q V
            have K : q≠x := fun e => V (Finset.mem_insert.mpr (Or.inl e))
            rw [Function.update_of_ne K]
            exact Q q (fun v => V (Finset.mem_insert.mpr (Or.inr v)))
    obtain ⟨U,J,_,K,_⟩ := edit Finset.univ
    have V : U=T := funext (fun x => K x (Finset.mem_univ _))
    exact V ▸ J

end ReversalFormal.SeparatedExitCopy
