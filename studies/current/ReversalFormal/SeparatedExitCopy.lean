import ReversalFormal.GeneralSingletons
import ReversalFormal.SpectrumDuality

namespace ReversalFormal.SeparatedExitCopy
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_zero turn_add turn_period turn_inj turn_start pp)
open ReversalFormal.GeneralGates (shift_to)

abbrev Core (l : Nat) := Fin (l+1)
abbrev Q (l : Nat) := Core l ⊕ Bool

def exit (l : Nat) : Core l := turn 0 1

def machine (l g : Nat) : DFA (Q l) where
  start := .inl 0
  step x b := match x with
    | .inr _ => .inr false
    | .inl x =>
      if b then .inl (turn x 1) else
      if x=exit l then .inr true else
      .inl (if x=0 then turn x g else x)
  final x := match x with | .inl _ => false | .inr b => b

def lift (T : Mask (Core l)) : Mask (Q l)
  | .inl x => T x
  | _ => false

def spin (T : Mask (Core l)) (k : Nat) : Mask (Core l) := fun x => T (turn x k)

def localGate (g : Nat) (a b : Core l) (T : Mask (Core l)) : Mask (Core l) :=
  fun x => if x=b then false else if x=a then T (turn x g) else T x

theorem spin_spin (T : Mask (Core l)) (a b : Nat) :
    spin (spin T a) b=spin T (b+a) := by
  funext x
  exact congrArg T (turn_add x b a)

theorem play_spin (l g : Nat) (T : Mask (Core l)) (k : Nat) :
    play (machine l g) (lift T) (pp k)=lift (spin T k) := by
  induction k with
  | zero =>
    funext q
    cases q with
    | inl x => exact congrArg T (turn_zero x).symm
    | inr _ => rfl
  | succ k ih =>
    rw [show pp (k+1)=pp k++[true] from List.replicate_succ',play_append,ih]
    funext q
    cases q with
    | inl x => exact congrArg T ((turn_add x 1 k).trans (congrArg (turn x) (Nat.add_comm 1 k)))
    | inr _ => rfl

theorem play_gate (l g : Nat) (T : Mask (Core l)) :
    pre (machine l g) false (lift T)=lift (localGate g 0 (exit l) T) := by
  funext q
  cases q with
  | inr _ => rfl
  | inl x =>
    change lift T ((machine l g).step (.inl x) false)=_
    by_cases E : x=exit l
    · simp [machine,lift,localGate,E]
    · change lift T (if x=exit l then Sum.inr true else
        Sum.inl (if x=0 then turn x g else x))=localGate g 0 (exit l) T x
      rw [if_neg E]
      unfold localGate
      rw [if_neg E]
      by_cases Z : x=0 <;> simp only [Z,if_true,if_false,lift]

def OnBlock (g : Nat) (r : Nat) (T : Mask (Core l)) : Prop :=
  ∀ x, T x=true → x.val%g=r

def OnOneBlock (g : Nat) (T : Mask (Core l)) : Prop :=
  ∃ r : Fin g, OnBlock g r.val T

theorem turn_residue (g : Nat) (G : g∣l+1) (x : Core l) (k : Nat) :
    (turn x k).val%g=(x.val+k)%g := Nat.mod_mod_of_dvd _ G

theorem rotate_on_block (g : Nat) (G : g∣l+1) (T : Mask (Core l)) (k : Nat)
    (H : OnOneBlock g T) : OnOneBlock g (spin T k) := by
  obtain ⟨r,R⟩ := H
  have gp : 0<g := r.isLt.pos
  by_cases E : ∃ y, spin T k y=true
  · obtain ⟨y,Y⟩ := E
    refine ⟨⟨y.val%g,Nat.mod_lt _ gp⟩,fun x X => ?_⟩
    have M := (R (turn x k) X).trans (R (turn y k) Y).symm
    rw [turn_residue g G,turn_residue g G] at M
    exact Nat.ModEq.add_right_cancel' k M
  · exact ⟨⟨0,gp⟩,fun x X => (E ⟨x,X⟩).elim⟩

theorem gate_on_block (g : Nat) (G : g∣l+1) (a b : Core l) (T : Mask (Core l))
    (H : OnOneBlock g T) : OnOneBlock g (localGate g a b T) := by
  obtain ⟨r,R⟩ := H
  refine ⟨r,fun x X => ?_⟩
  by_cases B : x=b
  · simp [localGate,B] at X
  · by_cases A : x=a
    · have J : T (turn x g)=true := by
        unfold localGate at X
        rw [if_neg B,if_pos A] at X
        exact X
      have K := R (turn x g) J
      rwa [turn_residue g G,Nat.add_mod_right] at K
    · exact R x (by simpa [localGate,B,A] using X)

theorem read_final_gate (l g : Nat) :
    pre (machine l g) false (machine l g).final=lift (fun x => decide (x=exit l)) := by
  funext q
  cases q with
  | inl x => by_cases E : x=exit l <;> simp [pre,machine,lift,E]
  | inr _ => rfl

theorem read_final_spin (l g : Nat) :
    pre (machine l g) true (machine l g).final=lift (fun _ => false) := by
  funext q
  cases q <;> rfl

theorem reached_one_block (l g : Nat) (gp : 0<g) (G : g∣l+1)
    (w : Word) (N : w≠[]) :
    ∃ T : Mask (Core l), OnOneBlock g T ∧ play (machine l g) (machine l g).final w=lift T := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b ih =>
    rw [play_append]
    by_cases E : w=[]
    · subst w
      cases b
      · exact ⟨_,⟨⟨(exit l).val%g,Nat.mod_lt _ gp⟩,fun x X => by
          have Y : x=exit l := of_decide_eq_true X
          rw [Y]⟩,read_final_gate l g⟩
      · exact ⟨_,⟨⟨0,gp⟩,by simp [OnBlock]⟩,read_final_spin l g⟩
    · obtain ⟨T,R,W⟩ := ih E
      rw [W]
      cases b
      · exact ⟨_,gate_on_block g G _ _ _ R,play_gate l g T⟩
      · exact ⟨_,rotate_on_block g G T 1 R,play_spin l g T 1⟩

theorem inl_run_spin (l g : Nat) (x : Core l) (k : Nat) :
    run (machine l g) (.inl x) (pp k)=.inl (turn x k) := by
  induction k generalizing x with
  | zero => simp [pp]
  | succ k ih =>
    rw [show pp (k+1)=true :: pp k from List.replicate_succ]
    change run (machine l g) (.inl (turn x 1)) (pp k)=_
    rw [ih,turn_add,Nat.add_comm]

theorem machine_accessible (l g : Nat) : accessible (machine l g) := by
  intro x
  cases x with
  | inl x => exact ⟨pp x.val,(inl_run_spin l g 0 x.val).trans (congrArg Sum.inl (turn_start x))⟩
  | inr b =>
    cases b
    · exact ⟨[true,false,true],by simp [run,machine,exit]⟩
    · exact ⟨[true,false],by simp [run,machine,exit]⟩

theorem machine_separates (l g : Nat) : separation (machine l g) := by
  intro u v H
  cases u with
  | inl x =>
    obtain ⟨k,K⟩ := shift_to x (exit l)
    have A := H (pp k++[false])
    rw [run_append,inl_run_spin,K] at A
    cases v with
    | inl y =>
      rw [run_append,inl_run_spin] at A
      have J : turn y k=exit l := by
        by_contra N
        simp [run,machine,N] at A
      exact congrArg Sum.inl (turn_inj k (K.trans J.symm))
    | inr b =>
      cases b with
      | true => have D := H []; exact False.elim (by simp [run,machine] at D)
      | false =>
        have D (w : Word) : run (machine l g) (.inr false) w=.inr false := by
          induction w with
          | nil => rfl
          | cons a w ih => exact ih
        rw [D] at A
        simp [run,machine] at A
  | inr b =>
    cases v with
    | inr c => exact congrArg Sum.inr (H [])
    | inl y =>
      cases b with
      | true => have D := H []; exact False.elim (by simp [run,machine] at D)
      | false =>
        obtain ⟨k,K⟩ := shift_to y (exit l)
        have D (w : Word) : run (machine l g) (.inr false) w=.inr false := by
          induction w with
          | nil => rfl
          | cons a w ih => exact ih
        have A := H (pp k++[false])
        rw [D,run_append,inl_run_spin,K] at A
        simp [run,machine] at A

theorem machine_prefixfree (l g : Nat) : prefixFree (accepts (machine l g)) := by
  intro u v H E
  have U : run (machine l g) (machine l g).start u=.inr true := by
    change (machine l g).final (run (machine l g) (machine l g).start u)=true at H
    generalize run (machine l g) (machine l g).start u=x at H ⊢
    rcases x with x|b
    · exact False.elim (by simpa [accepts,machine] using H)
    · cases b
      · exact False.elim (by simpa [accepts,machine] using H)
      · rfl
  cases v with
  | nil => rfl
  | cons a v =>
    have D (w : Word) : run (machine l g) (.inr false) w=.inr false := by
      induction w with
      | nil => rfl
      | cons a w ih => exact ih
    have W : run (machine l g) (machine l g).start (u++a::v)=.inr false := by
      rw [run_append,U]
      exact D v
    unfold accepts at E
    rw [W] at E
    contradiction

end ReversalFormal.SeparatedExitCopy
