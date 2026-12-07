import ReversalFormal.RareStepReduction

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise

/-- Explicit gap words with a short prefix and a regular long-gap tail.
They are formulas for arbitrary circumferences, not finite masks sampled
at selected circumferences. -/
def unitFirst (b x : Nat) : Prop := x=0 ∨ x%b=1
def unitSecond (b x : Nat) : Prop :=
  if b=2 then
    x=0 ∨ x=1 ∨ x=3 ∨ x=4 ∨ x=6 ∨ x=8 ∨ (9≤x ∧ x%2=1)
  else if b=3 then
    x=0 ∨ x=1 ∨ x=4 ∨ x=5 ∨ x=8 ∨ x=9 ∨ (10≤x ∧ x%3=1)
  else
    x=0 ∨ x=1 ∨ x=2 ∨ x=6 ∨ x=7 ∨ x=8 ∨ (9≤x ∧ x%4=1)
def twoFirst (x : Nat) : Prop := x=0 ∨ x%3=2
def twoSecond (x : Nat) : Prop := x=0 ∨ x=2 ∨ x=4 ∨ x=6 ∨ (8≤x ∧ x%3=2)

instance (b x : Nat) : Decidable (unitFirst b x) := by unfold unitFirst; infer_instance
instance (b x : Nat) : Decidable (unitSecond b x) := by
  unfold unitSecond
  split <;> try infer_instance
instance (x : Nat) : Decidable (twoFirst x) := by unfold twoFirst; infer_instance
instance (x : Nat) : Decidable (twoSecond x) := by unfold twoSecond; infer_instance

def wrap (m x d : Nat) := if x+d<m then x+d else x+d-m

theorem wrap_eq_mod {m x d : Nat} (hx : x<m) (hd : d≤m) :
    wrap m x d=(x+d)%m := by
  unfold wrap
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    symm
    calc
      _ = ((x+d-m)+m)%m := by rw [Nat.sub_add_cancel (by omega)]
      _ = (x+d-m)%m := Nat.add_mod_right _ _
      _ = _ := Nat.mod_eq_of_lt (by omega)

set_option maxHeartbeats 2000000 in
theorem unit_first_valid_nat (b m x : Nat) (hb : b=2 ∨ b=3 ∨ b=4)
    (hm : 17≤m) (hmod : m%b=1) (hx : x<m) (h : unitFirst b x) :
    unitFirst b (wrap m x 1) ↔ ¬unitFirst b (wrap m x b) := by
  rcases hb with rfl|rfl|rfl <;> simp only [unitFirst,wrap] at * <;>
    split <;> split <;> omega

set_option maxHeartbeats 2000000 in
theorem unit_second_valid_nat (b m x : Nat) (hb : b=2 ∨ b=3 ∨ b=4)
    (hm : 17≤m) (hmod : m%b=1) (hx : x<m) (h : unitSecond b x) :
    unitSecond b (wrap m x 1) ↔ ¬unitSecond b (wrap m x b) := by
  rcases hb with rfl|rfl|rfl <;> simp [unitSecond,wrap] at * <;>
    split <;> split <;> omega

theorem two_first_valid_nat (m x : Nat) (hm : 17≤m) (hmod : m%3=2)
    (hx : x<m) (h : twoFirst x) :
    twoFirst (wrap m x 2) ↔ ¬twoFirst (wrap m x 3) := by
  simp only [twoFirst,wrap] at *
  split <;> split <;> omega

theorem two_second_valid_nat (m x : Nat) (hm : 17≤m) (hmod : m%3=2)
    (hx : x<m) (h : twoSecond x) :
    twoSecond (wrap m x 2) ↔ ¬twoSecond (wrap m x 3) := by
  simp only [twoSecond,wrap] at *
  split <;> split <;> omega

def pattern {m : Nat} [NeZero m] (P : Nat → Prop) [DecidablePred P] : Finset (ZMod m) :=
  Finset.univ.filter (fun x => P x.val)

@[simp] theorem mem_pattern {m : Nat} [NeZero m] (P : Nat → Prop) [DecidablePred P]
    (x : ZMod m) : x∈pattern P ↔ P x.val := by simp [pattern]

theorem val_add_step {m : Nat} [NeZero m] (x : ZMod m) (d : Nat) (hd : d≤m) :
    (x+(d : ZMod m)).val=wrap m x.val d := by
  rw [wrap_eq_mod (ZMod.val_lt x) hd]
  have eq : x + (d : ZMod m) = ((x.val+d : Nat) : ZMod m) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val]
  rw [eq,ZMod.val_natCast]

theorem pattern_valid {m s t : Nat} [NeZero m] (P : Nat → Prop) [DecidablePred P]
    (hs : s≤m) (ht : t≤m) (H : ∀ x<m, P x → (P (wrap m x s) ↔ ¬P (wrap m x t))) :
    CircularValid (s : ZMod m) t (pattern P) := by
  intro z hz
  simp only [mem_pattern] at hz ⊢
  rw [val_add_step z s hs,val_add_step z t ht]
  exact H z.val (ZMod.val_lt z) hz

end ReversalFormal.ShortestCircular
