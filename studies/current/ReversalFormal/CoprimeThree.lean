import ReversalFormal.BaseSemantics

namespace ReversalFormal.CoprimeThree
open ReversalFormal

abbrev Long (m : Nat) := Fin (m+1)
abbrev Short := Fin 3

def turn (x : Fin (m+1)) (k : Nat) : Fin (m+1) :=
  ⟨(x.val+k)%(m+1), Nat.mod_lt _ (by omega)⟩

@[simp] theorem turn_zero (x : Fin (m+1)) : turn x 0 = x := by
  apply Fin.ext
  simp [turn, Nat.mod_eq_of_lt x.isLt]

theorem turn_add (x : Fin (m+1)) (j k : Nat) :
    turn (turn x j) k = turn x (j+k) := by
  apply Fin.ext
  change ((x.val+j)%(m+1)+k)%(m+1) = (x.val+(j+k))%(m+1)
  rw [Nat.mod_add_mod, Nat.add_assoc]

@[simp] theorem turn_period (x : Fin (m+1)) : turn x (m+1) = x := by
  apply Fin.ext
  change (x.val+(m+1))%(m+1) = x.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

theorem turn_inj (k : Nat) {x y : Fin (m+1)} (h : turn x k = turn y k) : x=y := by
  let r := (m+1) - k%(m+1)
  have e : (k+r)%(m+1)=0 := by
    dsimp [r]
    rw [Nat.add_mod]
    have hlt : k%(m+1) < m+1 := Nat.mod_lt _ (by omega)
    have f : k%(m+1) + ((m+1)-k%(m+1))%(m+1) =
        if k%(m+1) = 0 then 0 else m+1 := by
      split
      · rename_i h0
        simp [h0]
      · rename_i hz
        have lt : m+1-k%(m+1) < m+1 := by omega
        rw [Nat.mod_eq_of_lt lt]
        omega
    rw [f]
    split <;> simp
  have he (x : Fin (m+1)) : turn x (k+r)=x := by
    apply Fin.ext
    simp only [turn]
    rw [Nat.add_mod, e, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
  have hh := congrArg (fun y => turn y r) h
  rwa [turn_add,turn_add,he,he] at hh

theorem turn_to_zero (x : Fin (m+1)) : turn x ((m+1)-x.val) = 0 := by
  apply Fin.ext
  change (x.val+((m+1)-x.val))%(m+1)=0
  rw [Nat.add_sub_of_le (by omega : x.val≤m+1), Nat.mod_self]

inductive Pos (m : Nat) where
  | long : Long m → Pos m
  | short : Short → Pos m
  | finish
  | dead
deriving DecidableEq

structure Spec (m : Nat) where
  pivot : Long m
  pivot_ne_zero : pivot ≠ 0
  perm : ProofIso (Long m) (Long m)
  fixes_zero : perm.toFun 0 = 0

theorem perm_inj (P : Spec m) : Function.Injective P.perm.toFun := by
  intro x y h
  have e := congrArg P.perm.invFun h
  simpa only [P.perm.left_inv] using e

theorem perm_pivot_ne_zero (P : Spec m) : P.perm.toFun P.pivot ≠ 0 := by
  intro h
  exact P.pivot_ne_zero (perm_inj P (h.trans P.fixes_zero.symm))

def spin : Pos m → Pos m
  | .long x => .long (turn x 1)
  | .short x => .short (turn x 1)
  | .finish | .dead => .dead

def gate (P : Spec m) : Pos m → Pos m
  | .long x => if x = 0 then .finish else
      if x = P.pivot then .short 0 else .long (P.perm.toFun x)
  | .short x => if x = 0 ∨ x = 1 then .long (P.perm.toFun P.pivot) else .short x
  | .finish | .dead => .dead

def step (P : Spec m) (q : Pos m) (c : Bool) : Pos m :=
  if c then spin q else gate P q

def isFinal : Pos m → Bool
  | .finish => true
  | _ => false

def machine (P : Spec m) : DFA (Pos m) :=
  ⟨.long 0, step P, isFinal⟩

abbrev pp (k : Nat) : Word := List.replicate k true
abbrev bb : Word := [false]

@[simp] theorem step_true (P : Spec m) (q : Pos m) : (machine P).step q true=spin q := rfl
@[simp] theorem step_false (P : Spec m) (q : Pos m) : (machine P).step q false=gate P q := rfl

theorem run_pp_long (P : Spec m) (x : Long m) (k : Nat) :
    run (machine P) (.long x) (pp k) = .long (turn x k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [show pp (k+1) = true :: pp k from List.replicate_succ,run_cons,step_true]
    change run (machine P) (.long (turn x 1)) (pp k) = .long (turn x (k+1))
    rw [ih,turn_add,Nat.add_comm 1 k]

theorem run_pp_short (P : Spec m) (x : Short) (k : Nat) :
    run (machine P) (.short x) (pp k) = .short (turn x k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [show pp (k+1) = true :: pp k from List.replicate_succ,run_cons,step_true]
    change run (machine P) (.short (turn x 1)) (pp k) = .short (turn x (k+1))
    rw [ih,turn_add,Nat.add_comm 1 k]

@[simp] theorem run_dead (P : Spec m) (w : Word) :
    run (machine P) .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

theorem run_finish_nonempty (P : Spec m) (a : Bool) (w : Word) :
    run (machine P) .finish (a :: w) = .dead := by
  cases a <;> exact run_dead P w

theorem turn_start (x : Fin (m+1)) : turn 0 x.val = x := by
  apply Fin.ext
  change (0+x.val)%(m+1)=x.val
  simp [Nat.mod_eq_of_lt x.isLt]

theorem source_accessible (P : Spec m) : accessible (machine P) := by
  intro q
  cases q with
  | long x =>
    refine ⟨pp x.val, ?_⟩
    change run (machine P) (.long 0) _ = _
    rw [run_pp_long,turn_start]
  | short x =>
    refine ⟨pp P.pivot.val ++ bb ++ pp x.val, ?_⟩
    repeat rw [run_append]
    change run (machine P) (gate P (run (machine P) (.long 0) (pp P.pivot.val))) _ = _
    rw [run_pp_long,turn_start]
    simp only [gate, P.pivot_ne_zero, if_false, if_true]
    rw [run_pp_short,turn_start]
  | finish =>
    exact ⟨bb, by change gate P (.long 0) = .finish; simp [gate]⟩
  | dead =>
    exact ⟨[false,false], by
      change gate P (gate P (.long 0)) = .dead
      simp [gate]⟩

theorem source_prefix_free (P : Spec m) : prefixFree (accepts (machine P)) := by
  intro u v hu huv
  have h : run (machine P) (.long 0) u = .finish := by
    change isFinal (run (machine P) (.long 0) u)=true at hu
    cases e : run (machine P) (.long 0) u <;> simp_all [isFinal]
  by_cases hv : v=[]
  · exact hv
  · cases v with
    | nil => contradiction
    | cons c v =>
      change isFinal (run (machine P) (.long 0) (u ++ c::v))=true at huv
      rw [run_append,h,run_finish_nonempty] at huv
      contradiction

def single [DecidableEq Q] (q : Q) : Mask Q := fun r => decide (r=q)
def pair [DecidableEq Q] (q r : Q) : Mask Q := fun v => decide (v=q ∨ v=r)
def emptyMask : Mask Q := fun _ => false

theorem isFinal_single : (isFinal : Mask (Pos m)) = single .finish := by
  funext q
  cases q <;> rfl

theorem pre_root_b (P : Spec m) :
    pre (machine P) false isFinal = single (.long 0) := by
  funext q
  cases q with
  | long x =>
    by_cases hx : x=0
    · subst x; simp [pre,gate,isFinal,single]
    · by_cases ha : x=P.pivot
      · subst x; simp [pre,gate,isFinal,single,P.pivot_ne_zero]
      · simp [pre,gate,isFinal,single,hx,ha]
  | short x => by_cases hx : x=0∨x=1 <;> simp [pre,gate,isFinal,single,hx]
  | finish => rfl
  | dead => rfl

theorem pre_root_p (P : Spec m) :
    pre (machine P) true isFinal = emptyMask := by
  funext q
  cases q <;> rfl

theorem pre_rotate_long (P : Spec m) (x : Long m) (k : Nat) :
    play (machine P) (single (.long (turn x k))) (pp k) = single (.long x) := by
  funext q
  rw [play_spec,List.reverse_replicate]
  cases q with
  | long y =>
    rw [run_pp_long]
    simp only [single,Pos.long.injEq]
    by_cases e : y=x
    · subst y; simp
    · have diff : turn y k ≠ turn x k := fun hh => e (turn_inj k hh)
      simp [e,diff]
  | short y => rw [run_pp_short]; rfl
  | finish =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ, run_finish_nonempty]
      rfl
  | dead => rw [run_dead]; rfl

theorem reached_long (P : Spec m) (x : Long m) :
    ∃ w, play (machine P) isFinal w = single (.long x) := by
  let k := (m+1)-x.val
  refine ⟨bb ++ pp k, ?_⟩
  rw [play_append]
  change play (machine P) (pre (machine P) false isFinal) (pp k) = _
  rw [pre_root_b, ← turn_to_zero x]
  exact pre_rotate_long P x k

theorem pre_b_short_pair (P : Spec m) :
    pre (machine P) false (single (.long (P.perm.toFun P.pivot))) =
      pair (.short 0) (.short 1) := by
  funext q
  cases q with
  | long x =>
    by_cases hz : x=0
    · simp [pre,gate,hz,single,pair]
    · by_cases hp : x=P.pivot
      · simp [pre,gate,hp,single,pair,P.pivot_ne_zero]
      · have he : P.perm.toFun x ≠ P.perm.toFun P.pivot := fun h => hp (perm_inj P h)
        simp [pre,gate,hz,hp,he,single,pair]
  | short x =>
    by_cases h : x=0∨x=1 <;> simp [pre,gate,h,single,pair]
  | finish => rfl
  | dead => rfl

theorem short_cases (x : Short) : x=0∨x=1∨x=2 := by
  have h := x.isLt
  by_cases h0 : x.val=0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : x.val=1
  · exact Or.inr (Or.inl (Fin.ext h1))
  exact Or.inr (Or.inr (Fin.ext (by omega)))

theorem pair_rotates (P : Spec m) :
    play (machine P) (pair (.short 0) (.short 1)) (pp 2) =
        pair (.short 1) (.short 2) := by
  funext q
  rw [play_spec,List.reverse_replicate]
  cases q with
  | long x => rw [run_pp_long]; rfl
  | short x => rw [run_pp_short]; rcases short_cases x with h|h|h <;> subst x <;> rfl
  | finish => rfl
  | dead => rfl

theorem pair_closes (P : Spec m) :
    pre (machine P) false (pair (.short 1) (.short 2)) = single (.short 2) := by
  funext q
  cases q with
  | long x =>
    change pair (.short 1) (.short 2) (gate P (.long x)) = single (Pos.short (m:=m) 2) (Pos.long x)
    by_cases h : x=0
    · simp [gate,h,pair,single]
    · by_cases e : x=P.pivot <;> simp [gate,h,e,P.pivot_ne_zero,pair,single]
  | short x => rcases short_cases x with h|h|h <;> subst x <;> rfl
  | finish => rfl
  | dead => rfl

theorem short_rotates (P : Spec m) (x : Short) :
    play (machine P) (single (.short 2)) (pp (2-x.val)) = single (.short x) := by
  rcases short_cases x with h|h|h <;> subst x
  all_goals
    funext q
    cases q with
    | long y => rfl
    | short y => rcases short_cases y with hy|hy|hy <;> subst y <;> rfl
    | finish => rfl
    | dead => rfl

theorem reached_short (P : Spec m) (x : Short) :
    ∃ w, play (machine P) isFinal w = single (.short x) := by
  obtain ⟨u, hu⟩ := reached_long P (P.perm.toFun P.pivot)
  refine ⟨((u++bb)++pp 2)++bb++pp (2-x.val), ?_⟩
  rw [play_append,play_append,play_append,play_append,hu]
  change play (machine P) (play (machine P)
    (pre (machine P) false (single (.long (P.perm.toFun P.pivot)))) (pp 2)) (bb++pp (2-x.val)) = _
  rw [pre_b_short_pair,pair_rotates,play_append]
  change play (machine P) (pre (machine P) false (pair (.short 1) (.short 2))) _ = _
  rw [pair_closes,short_rotates]

theorem reached_empty (P : Spec m) :
    play (machine P) isFinal [true] = emptyMask := pre_root_p P

theorem source_separated (P : Spec m) : separation (machine P) := by
  intro q r same
  have h : isFinal q=isFinal r := same []
  cases q with
  | long x =>
    obtain ⟨w,hw⟩ := reached_long P x
    have e := same w.reverse
    change isFinal (run (machine P) (.long x) w.reverse) = isFinal (run (machine P) r w.reverse) at e
    have a := play_spec (machine P) isFinal w (.long x)
    have b := play_spec (machine P) isFinal w r
    rw [hw] at a b
    have ee : (single (.long x)) r=true := by rw [b,←e,←a]; simp [single]
    exact (of_decide_eq_true ee).symm
  | short x =>
    obtain ⟨w,hw⟩ := reached_short P x
    have e := same w.reverse
    change isFinal (run (machine P) (.short x) w.reverse) = isFinal (run (machine P) r w.reverse) at e
    have a := play_spec (machine P) isFinal w (.short x)
    have b := play_spec (machine P) isFinal w r
    rw [hw] at a b
    have ee : (single (.short x)) r=true := by rw [b,←e,←a]; simp [single]
    exact (of_decide_eq_true ee).symm
  | finish => cases r <;> simp_all [isFinal]
  | dead =>
    cases r with
    | long x =>
      obtain ⟨w,hw⟩ := reached_long P x
      have e := play_spec (machine P) isFinal w (.long x)
      have hr := same w.reverse
      change isFinal (run (machine P) .dead w.reverse) = isFinal (run (machine P) _ w.reverse) at hr
      rw [hw,←hr,run_dead] at e
      simp [single,isFinal] at e
    | short x =>
      obtain ⟨w,hw⟩ := reached_short P x
      have e := play_spec (machine P) isFinal w (.short x)
      have hr := same w.reverse
      change isFinal (run (machine P) .dead w.reverse) = isFinal (run (machine P) _ w.reverse) at hr
      rw [hw,←hr,run_dead] at e
      simp [single,isFinal] at e
    | finish => contradiction
    | dead => rfl

noncomputable def sourceMinimal (P : Spec m) :
    ProofIso (Pos m) (Residuals (accepts (machine P))) :=
  originalEquiv (machine P) (source_accessible P) (source_separated P)

noncomputable def reversedResiduals (P : Spec m) :
    ProofIso (Reached (machine P)) (Residuals (reverseLang (accepts (machine P)))) :=
  reversedEquiv (machine P) (source_accessible P)

#print axioms source_prefix_free
#print axioms reached_long
#print axioms reached_short
#print axioms sourceMinimal
#print axioms reversedResiduals

end ReversalFormal.CoprimeThree
