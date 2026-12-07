import ReversalFormal.FourWitnessGate

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_start turn_inj single emptyMask)

def fourMask (L0 : L l→Bool) (S0 : S 2→Bool) (c : Bool) : Mask (Pos l 2 1) := fun
  | .long x => L0 x
  | .short x => S0 x
  | .chain _ => c
  | .finish | .dead => false

abbrev oneAt [DecidableEq A] (u : A) : A→Bool := fun x => decide (x=u)
abbrev twoAt [DecidableEq A] (u v : A) : A→Bool := fun x => decide (x=u ∨ x=v)
abbrev zeros {A : Type*} : A→Bool := fun _ => false

theorem fourUndo_mask (h : L l) (j : S 2) (b : Bool) (L0 : L l→Bool) (S0 : S 2→Bool) (c : Bool) :
    fourUndo h j b (fourMask L0 S0 c)=
      fourMask (fun x => if x=h then b else if x=turn h 1 then S0 j else L0 x)
        (fun x => if x=j then L0 (turn h 1) else if x=turn j 1 then false else c)
        (S0 (turn j 2)) := by
  funext z
  cases z <;> rfl

theorem short_prev_two (v : S 2) : ∃ j : S 2, turn j 2=v := by
  fin_cases v
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨0,by decide⟩

theorem long_ne_twice {l : ℕ} (large : 2<l+1) (u : L l) : turn u 2≠u := by
  intro J
  have e : turn (turn (0:L l) 2) u.val=turn 0 u.val := by
    rw [turn_plus_comm,turn_start,J]
  have O := turn_inj _ e
  have V := congrArg Fin.val O
  simp [turn,Nat.mod_eq_of_lt large] at V

theorem long_prev (u : L l) : ∃ h : L l, turn h 1=u := by
  apply Finite.surjective_of_injective (f:=fun h : L l => turn h 1)
  intro a b
  exact turn_inj _

theorem four_pair_hit {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) (j : S 2) :
    Hit (standardSpec l 2 hl) 1 (fourMask zeros (twoAt j (turn j 2)) false) := by
  let v := turn j 2
  let T : Mask (Pos l 2 1) := fourMask zeros (twoAt j v) false
  have n := short_three_ne j
  have Ttie : T (.short v)=T (.short (turn v 1)) := by
    rw [show turn v 1=j from n.2.2.2]
    simp [T,fourMask,v]
  have st := fourUndo_back hl h3 (0:L l) v false T ⟨rfl,rfl⟩ rfl Ttie
  apply st.hit
  have eq : fourUndo 0 v false T=single (.long (turn (0:L l) 1)) := by
    rw [show T=fourMask zeros (twoAt j v) false from rfl,fourUndo_mask]
    funext z
    have nv := boundary_points_ne hl (0:L l)
    cases z with
    | long u =>
      by_cases U : u=turn (0:L l) 1
      · subst u; simp [fourMask,single,nv]
      · by_cases E : u=0
        · subst u; simp [fourMask,single,nv.symm]
        · simp [fourMask,single,U,E]
    | short u => simp [fourMask,single,zeros]
    | chain i =>
      change decide (turn v 2=j ∨ turn v 2=v)=false
      fin_cases j <;> decide
    | finish | dead => rfl
  rw [eq]
  exact long_hit _ 1 _

theorem four_long_chain_hit {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) (u : L l) :
    Hit (standardSpec l 2 hl) 1 (fourMask (oneAt u) zeros true) := by
  obtain ⟨h,H⟩ := long_prev u
  have hu : h≠u := fun e => boundary_points_ne hl h (H.trans e.symm)
  let T : Mask (Pos l 2 1) := fourMask (oneAt u) zeros true
  have st := fourUndo_back hl h3 h (0:S 2) false T ⟨rfl,rfl⟩ (by simp [T,fourMask,hu]) rfl
  apply st.hit
  have eq : fourUndo h 0 false T=fourMask zeros (twoAt (0:S 2) (turn 0 2)) false := by
    rw [show T=fourMask (oneAt u) zeros true from rfl,fourUndo_mask,H]
    funext z
    cases z with
    | long x =>
      by_cases J : x=u <;> simp [fourMask,zeros,J]
    | short x => fin_cases x <;> simp [fourMask,oneAt,twoAt,turn] <;> decide
    | chain i => rfl
    | finish | dead => rfl
  rw [eq]
  exact four_pair_hit hl h3 0

theorem four_long_short_hit {l : ℕ} (hl : 0<l) (large : 2<l+1) (h3 : ¬3∣l+1)
    (u : L l) (v : S 2) :
    Hit (standardSpec l 2 hl) 1 (fourMask (oneAt u) (oneAt v) false) := by
  obtain ⟨j,J⟩ := short_prev_two v
  have n := short_three_ne j
  let h := turn u 1
  have hu : h≠u := boundary_points_ne hl u
  have yu : turn h 1≠u := by
    unfold h
    rw [turn_add]
    exact long_ne_twice large u
  let T : Mask (Pos l 2 1) := fourMask (oneAt u) (oneAt v) false
  have zero : T (.long h)=false := by simp [T,fourMask,hu]
  have tie : T (.short j)=T (.short (turn j 1)) := by simp [T,fourMask,←J,n.2.1.symm,n.2.2.1.symm]
  have st := fourUndo_back hl h3 h j false T ⟨rfl,rfl⟩ zero tie
  apply st.hit
  have eq : fourUndo h j false T=fourMask (oneAt u) zeros true := by
    rw [show T=fourMask (oneAt u) (oneAt v) false from rfl,fourUndo_mask]
    funext z
    cases z with
    | long x =>
      by_cases H : x=h
      · subst x; simp [fourMask,hu]
      · by_cases Y : x=turn h 1
        · subst x; simp [fourMask,H,yu,←J,n.2.1.symm]
        · simp [fourMask,H,Y]
    | short x => simp [fourMask,zeros,yu]
    | chain i => simp [fourMask,J]
    | finish | dead => rfl
  rw [eq]
  exact four_long_chain_hit hl h3 u

theorem four_pure_short_chain_hit {l : ℕ} (hl : 0<l) (large : 2<l+1) (h3 : ¬3∣l+1) (v : S 2) :
    Hit (standardSpec l 2 hl) 1 (fourMask zeros (oneAt v) true : Mask (Pos l 2 1)) := by
  obtain ⟨j,J⟩ := short_prev_two v
  have n := short_three_ne j
  let u : L l := 0
  let T : Mask (Pos l 2 1) := fourMask zeros (oneAt v) true
  have tie : T (.short j)=T (.short (turn j 1)) := by simp [T,fourMask,←J,n.2.1.symm,n.2.2.1.symm]
  have st := fourUndo_back hl h3 u j true T ⟨rfl,rfl⟩ rfl tie
  apply st.hit
  have eq : fourUndo u j true T=fourMask (oneAt u) (oneAt v) true := by
    rw [show T=fourMask zeros (oneAt v) true from rfl,fourUndo_mask]
    funext z
    cases z with
    | long x =>
      by_cases H : x=u
      · simp [fourMask,H]
      · simp [fourMask,H,zeros,oneAt,←J,n.2.1.symm]
    | short x =>
      rw [←J]
      rcases short_three_cases j x with E|E|E <;> subst x <;>
        simp [fourMask,zeros,n.1,n.2.1,n.2.1.symm,n.2.2.1,n.2.2.1.symm]
    | chain i => simp [fourMask,J]
    | finish | dead => rfl
  rw [eq]
  obtain ⟨h,H⟩ := long_prev u
  have hu : h≠u := fun e => boundary_points_ne hl h (H.trans e.symm)
  let A : Mask (Pos l 2 1) := fourMask (oneAt u) (oneAt v) true
  have az : A (.long h)=false := by simp [A,fourMask,hu]
  have atie : A (.short j)=A (.short (turn j 1)) := by simp [A,fourMask,←J,n.2.1.symm,n.2.2.1.symm]
  have st2 := fourUndo_back hl h3 h j false A ⟨rfl,rfl⟩ az atie
  apply st2.hit
  have eq2 : fourUndo h j false A=fourMask zeros (twoAt j v) true := by
    rw [show A=fourMask (oneAt u) (oneAt v) true from rfl,fourUndo_mask,H]
    funext z
    cases z with
    | long x =>
      by_cases E : x=u <;> simp [fourMask,E,zeros,←J,n.2.1.symm]
    | short x =>
      rw [←J]
      rcases short_three_cases j x with E|E|E <;> subst x <;>
        simp [fourMask,n.1,n.1.symm,n.2.1,n.2.2.1,n.2.2.1.symm]
    | chain i => simp [fourMask,J]
    | finish | dead => rfl
  rw [eq2]
  let B : Mask (Pos l 2 1) := fourMask zeros (twoAt j v) true
  have btie : B (.short v)=B (.short (turn v 1)) := by
    rw [show turn v 1=j from J ▸ n.2.2.2]
    simp [B,fourMask]
  have st3 := fourUndo_back hl h3 (0:L l) v false B ⟨rfl,rfl⟩ rfl btie
  apply st3.hit
  have eq3 : fourUndo 0 v false B=fourMask (oneAt (turn (0:L l) 1)) (oneAt (turn v 2)) false := by
    rw [show B=fourMask zeros (twoAt j v) true from rfl,fourUndo_mask]
    funext z
    cases z with
    | long x =>
      have nv := boundary_points_ne hl (0:L l)
      by_cases U : x=turn (0:L l) 1
      · subst x; simp [fourMask,nv]
      · by_cases E : x=0 <;> simp [fourMask,U,E,zeros,nv.symm]
    | short x =>
      have nv := short_three_ne v
      rcases short_three_cases v x with E|E|E <;> subst x <;>
        simp [fourMask,zeros,nv.1,nv.2.1,nv.2.1.symm,nv.2.2.1,nv.2.2.1.symm]
    | chain i =>
      change decide (turn v 2=j ∨ turn v 2=v)=false
      rw [←J]
      fin_cases j <;> decide
    | finish | dead => rfl
  rw [eq3]
  exact four_long_short_hit hl large h3 _ _

end ReversalFormal.GeneralGates
