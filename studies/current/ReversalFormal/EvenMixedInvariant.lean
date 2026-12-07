import ReversalFormal.UpperBandComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add single emptyMask)

def bothPhase (T : Mask (Pos l d m)) (k : ℕ) : Prop :=
  T (.long (turn 0 k))=false ∧ T (.short (turn 0 k))=T (.short (turn (dup l d) k))

def HasLocalPhase (T : Mask (Pos l d m)) : Prop :=
  ∃ k, bothPhase T k

def rotated (T : Mask (Pos l d m)) (k : ℕ) : Mask (Pos l d m) :=
  fun z => T (coreTurn k z)

theorem rotated_comp (T : Mask (Pos l d m)) (i j : ℕ) :
    rotated (rotated T i) j=rotated T (j+i) := by
  funext z
  unfold rotated
  rw [coreTurn_add]

theorem rotated_mod (T : Mask (Pos l d m)) (i : ℕ) :
    rotated T i=rotated T (i%Nat.lcm (l+1) (d+1)) := by
  unfold rotated
  funext z
  let H := Nat.lcm (l+1) (d+1)
  have eq : i=i%H+H*(i/H) := (Nat.mod_add_div _ _).symm
  have Z : ∀ z : Pos l d m, ∀ n, coreTurn (H*n) z=z := by
    intro z n
    induction n with
    | zero => cases z <;> simp [coreTurn,CoprimeThree.turn_zero]
    | succ n ih =>
      rw [Nat.mul_succ,←coreTurn_add,ih]
      exact coreTurn_period z
  calc
    T (coreTurn i z)=T (coreTurn (i%H+H*(i/H)) z) := congrArg (fun j => T (coreTurn j z)) eq
    _=T (coreTurn (i%H) z) := by rw [←coreTurn_add,Z]

theorem pre_spin_is_rotated (P : Spec l d) (T : Mask (Pos l d m)) (Tc : CoreOnly T) :
    pre (machine P m) true T=rotated T 1 := by
  funext z
  cases z with
  | finish => exact Tc.2.trans Tc.1.symm
  | dead => rfl
  | long u => rfl
  | short u => rfl
  | chain u => rfl

theorem phase_shift_down (T : Mask (Pos l d m)) (k : ℕ) (H : bothPhase T k) :
    bothPhase (rotated T 1) (k+(Nat.lcm (l+1) (d+1)-1)) := by
  let N := Nat.lcm (l+1) (d+1)
  have np : 0<N := Nat.lcm_pos (by omega) (by omega)
  have EQ : k+(N-1)+1=k+N := by omega
  have port (z : Pos l d m) : coreTurn 1 (coreTurn (k+(N-1)) z)=coreTurn k z := by
    rw [coreTurn_add,EQ,←coreTurn_add]
    exact coreTurn_period _
  have HH (x : L l) : turn (turn x (k+(N-1))) 1=turn x k :=
    Pos.long.inj (port (.long x))
  have SS (x : S d) : turn (turn x (k+(N-1))) 1=turn x k :=
    Pos.short.inj (port (.short x))
  unfold bothPhase rotated
  change T (.long (turn (turn 0 (k+(N-1))) 1))=false ∧
    T (.short (turn (turn 0 (k+(N-1))) 1))=T (.short (turn (turn (dup l d) (k+(N-1))) 1))
  rw [HH,SS,SS]
  exact H

theorem local_phase_iff_small (T : Mask (Pos l d m)) :
    HasLocalPhase T ↔ ∃ k : Fin (Nat.lcm (l+1) (d+1)), bothPhase T k.val := by
  constructor
  · rintro ⟨k,H⟩
    let M := Nat.lcm (l+1) (d+1)
    let n : Fin M := ⟨k%M,Nat.mod_lt _ (Nat.lcm_pos (by omega) (by omega))⟩
    refine ⟨n,?_⟩
    have E := rotated_mod T k
    have El := congrFun E (.long (0:L l))
    have Es := congrFun E (.short (0:S d))
    have Ed := congrFun E (.short (dup l d))
    unfold bothPhase at *
    exact ⟨El.symm.trans H.1,Es.symm.trans (H.2.trans Ed)⟩
  · rintro ⟨k,H⟩
    exact ⟨k.val,H⟩

theorem phase_b_after_core (P : Spec l d) (T : Mask (Pos l d m)) (Tc : CoreOnly T) :
    bothPhase (pre (machine P m) false T) 0 := by
  constructor
  · simpa [CoprimeThree.turn_zero,pre,machine,gate] using Tc.1
  · change T (gate P (.short (turn 0 0)))=T (gate P (.short (turn (dup l d) 0)))
    simp [CoprimeThree.turn_zero,gate]

/-- A reachable nonseed mask has a last gate followed by a rotation.
The predecessor itself is a reachable, nonempty-word core mask. -/
theorem general_last_gate {l d m : ℕ} (P : Spec l d) (w : Word) (hw : w≠[]) :
    let X := play (machine P m) (machine P m).final w
    X=emptyMask ∨ (∃ k, X=rotated (single (.long 0)) k) ∨
      ∃ (Y : Mask (Pos l d m)) (k : Nat) (v : Word), v≠[] ∧
        Y=play (machine P m) (machine P m).final v ∧
        X=rotated (pre (machine P m) false Y) k := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w b ih =>
    dsimp only
    rw [play_append]
    change _ ∨ _ ∨ _
    by_cases E : w=[]
    · subst w
      cases b
      · refine Or.inr (Or.inl ⟨0,?_⟩)
        rw [show play (machine P m) (machine P m).final []=(machine P m).final from rfl]
        change pre (machine P m) false (machine P m).final=rotated (single (.long 0)) 0
        rw [first_pre]
        funext z; cases z <;> simp [rotated,coreTurn,CoprimeThree.turn_zero]
      · apply Or.inl
        funext z; cases z <;> rfl
    let Y := play (machine P m) (machine P m).final w
    have Yc := (nonempty_reverse_core P w E : Y .finish=false ∧ Y .dead=false)
    cases b
    · refine Or.inr (Or.inr ⟨Y,0,w,E,rfl,?_⟩)
      change pre (machine P m) false Y=rotated (pre (machine P m) false Y) 0
      funext z; cases z <;> simp [rotated,coreTurn,CoprimeThree.turn_zero]
    · have rot : play (machine P m) Y [true]=rotated Y 1 := pre_spin_is_rotated P Y Yc
      rw [show play (machine P m) (play (machine P m) (machine P m).final w) [true]=rotated Y 1 from rot]
      rcases ih E with H|⟨k,H⟩|⟨Z,k,v,hv,hz,H⟩
      · left
        rw [show Y=emptyMask from H]
        rfl
      · right; left
        exact ⟨1+k,by rw [show Y=rotated (single (.long 0)) k from H,rotated_comp]⟩
      · right; right
        exact ⟨Z,1+k,v,hv,hz,by rw [show Y=rotated (pre (machine P m) false Z) k from H,rotated_comp]⟩

theorem reachable_has_local_phase {l d m : ℕ} (hl : 0<l) (P : Spec l d) (w : Word) (hw : w≠[]) :
    HasLocalPhase (play (machine P m) (machine P m).final w) := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w b ih =>
    rw [play_append]
    change HasLocalPhase (pre (machine P m) b (play (machine P m) (machine P m).final w))
    by_cases E : w=[]
    · subst w
      cases b
      · change HasLocalPhase (pre (machine P m) false (machine P m).final)
        rw [first_pre]
        refine ⟨1,?_⟩
        have B : (turn (0:L l) 1)≠0 := by
          intro h
          have U := congrArg Fin.val h
          simp [turn,Nat.mod_eq_of_lt (show 1<l+1 by omega)] at U
        simp [bothPhase,single,B]
      · refine ⟨0,?_⟩
        constructor <;> rfl
    let Y := play (machine P m) (machine P m).final w
    have Yc := (nonempty_reverse_core P w E : Y .finish=false ∧ Y .dead=false)
    cases b
    · exact ⟨0,phase_b_after_core P Y Yc⟩
    · change HasLocalPhase (pre (machine P m) true Y)
      rw [pre_spin_is_rotated P Y Yc]
      obtain ⟨k,K⟩ := ih E
      exact ⟨_,phase_shift_down Y k K⟩

end ReversalFormal.GeneralGates
