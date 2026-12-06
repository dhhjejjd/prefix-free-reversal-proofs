import Std

/- Analytical lemmas for the research note. No computation on a fixed DFA is used. -/
namespace ObstructionKernel

universe u v

inductive Walk {A : Type u} (edge : A → A → Prop) (start : A) : A → Prop
  | here : Walk edge start start
  | step {x y} : Walk edge start x → edge x y → Walk edge start y

/-- The union-of-obstructions criterion, as an exact reachability duality. -/
theorem escape_iff {A : Type u} (edge : A → A → Prop) (goodExit : A → Prop) (z : A) :
    (∃ y, Walk edge z y ∧ goodExit y) ↔
      ¬ ∃ B : A → Prop, B z ∧
          (∀ ⦃x y⦄, B x → edge x y → B y) ∧
          (∀ ⦃x⦄, B x → ¬ goodExit x) := by
  constructor
  · rintro ⟨y, hy, ok⟩ ⟨B, bz, hclosed, hbad⟩
    have hs {v : A} (p : Walk edge z v) : B v := by
      induction p with
      | here => exact bz
      | step _ e ih => exact hclosed ih e
    exact hbad (hs hy) ok
  · intro noTrap
    apply Classical.byContradiction
    intro noExit
    apply noTrap
    refine ⟨Walk edge z, Walk.here, ?_, ?_⟩
    · intro x y h e; exact Walk.step h e
    · intro x hy ok; exact noExit ⟨x, hy, ok⟩

/-- An escape path can be lifted step by step even if a decreasing witness
    is discovered before the last step. -/
theorem lift_or_decrease {A : Type u} {B : Type v}
    (edge : A → A → Prop) (lifted : B → B → Prop) (neck : B → A)
    (progress : B → Prop)
    (simulate : ∀ (x : B) (y : A), edge (neck x) y →
      ∃ b : B, Walk lifted x b ∧ (progress b ∨ neck b = y))
    (x : B) {y : A} (p : Walk edge (neck x) y) :
    ∃ b : B, Walk lifted x b ∧ (progress b ∨ neck b = y) := by
  have appendWalk (a b c : B) (h1 : Walk lifted a b) (h2 : Walk lifted b c) :
      Walk lifted a c := by
    induction h2 with
    | here => exact h1
    | step _ h ih => exact Walk.step ih h
  induction p with
  | here => exact ⟨x, Walk.here, Or.inr rfl⟩
  | @step u v _ euv ih =>
    obtain ⟨b, hxb, hb⟩ := ih
    rcases hb with decreased | eq
    · exact ⟨b, hxb, Or.inl decreased⟩
    · have e : edge (neck b) v := by simpa only [eq] using euv
      obtain ⟨c, hbc, hc⟩ := simulate b v e
      exact ⟨c, appendWalk x b c hxb hbc, hc⟩

/-- Formal integer bookkeeping for the directed phase graph. -/
theorem phase_update (q x t u image : Int) (_qpos : 0 < q)
    (offset : u % q = (x - t) % q) :
    ((x - u + image) - (t + 1)) % q = (image - 1) % q := by
  have h0 : ((x - t) - u) % q = 0 := by
    rw [Int.sub_emod, offset, Int.sub_self, Int.zero_emod]
  have diff : x - u + image - (t+1) = ((x-t)-u) + (image-1) := by omega
  rw [diff, Int.add_emod, h0, Int.zero_add, Int.emod_emod]

-- Only long and short indicators are used by the obstruction.
structure Pattern (q L D : Nat) where
  long : Fin q → Fin L → Bool
  short : Fin q → Fin D → Bool

def Alt (D : Nat) (flip : Bool) (x : Fin D) : Bool :=
  if x.val % 2 = 0 then flip else !flip

def succWrap {D : Nat} (x : Fin D) : Fin D :=
  ⟨(x.val + 1) % D, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

/-- An alternating pattern exists on every even cyclic component, including wrap. -/
theorem alt_ne_succ {D : Nat} (even : D % 2 = 0) (flip : Bool) (x : Fin D) :
    Alt D flip x ≠ Alt D flip (succWrap x) := by
  have hw : x.val + 1 ≤ D := by omega
  rcases Nat.lt_or_eq_of_le hw with lt | eq
  · have r : (succWrap x).val = x.val + 1 := Nat.mod_eq_of_lt lt
    unfold Alt
    rw [r]
    by_cases h : x.val % 2 = 0
    · have no : (x.val + 1) % 2 ≠ 0 := by omega
      cases flip <;> simp [h, no]
    · have yes : (x.val + 1) % 2 = 0 := by omega
      cases flip <;> simp [h, yes]
  · have r : (succWrap x).val = 0 := by
      change (x.val + 1) % D = 0
      rw [eq, Nat.mod_self]
    have odd : x.val % 2 ≠ 0 := by omega
    cases flip <;> simp [Alt, r, odd]

def Excluded {q L D : Nat} (T : Pattern q L D) : Prop :=
  ∀ phase : Fin q, (∃ h, T.long phase h = false) →
    ∀ j, T.short phase j ≠ T.short phase (succWrap j)

def GateImage {q L D : Nat} (T : Pattern q L D) : Prop :=
  ∃ phase : Fin q, ∃ h j, T.long phase h = false ∧
    T.short phase j = T.short phase (succWrap j)

/-- Every inverse gate output has the zero-anchor/equal-pair property,
    so it cannot be one of the alternating patterns. -/
theorem excluded_not_gate {q L D : Nat} {T : Pattern q L D}
    (excluded : Excluded T) : ¬ GateImage T := by
  rintro ⟨phase, h, j, zero, same⟩
  exact excluded phase ⟨h, zero⟩ j same

/-- A word normal form: either a rotated seed or a rotated last gate. -/
theorem missing_from_word_normal_form {A : Type u}
    (Excluded Seed Gate : A → Prop) (rotate : Nat → A → A)
    (eachSeed : ∀ s, Seed s → ¬ Excluded s)
    (eachGate : ∀ s, Gate s → ¬ Excluded s)
    (rotation : ∀ j s, Excluded (rotate j s) → Excluded s)
    {target : A} (bad : Excluded target) :
    ¬ (∃ j s, (Seed s ∨ Gate s) ∧ target = rotate j s) := by
  rintro ⟨j, s, hs, rfl⟩
  rcases hs with hs | hs
  · exact eachSeed s hs (rotation j s bad)
  · exact eachGate s hs (rotation j s bad)

theorem ratio_num_step (h : Nat) (positive : 0 < h) :
    (2^h - 1) * (h+1) < (2^(h+1) - 1) * h := by
  rw [Nat.pow_succ]
  have p : 0 < 2^h := Nat.two_pow_pos h
  have ident1 : (2^h - 1) * (h+1) + (h+1) = 2^h * (h+1) := by
    calc
      _ = (2^h - 1 + 1) * (h+1) := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel p]
  have p2 : 1 ≤ 2^h*2 := by omega
  have ident2 : (2^h*2 - 1) * h + h = (2^h*2) * h := by
    calc
      _ = (2^h*2 - 1 + 1) * h := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel p2]
  have p3 : 2^h ≤ 2^h*h := by
    calc
      2^h = 2^h*1 := (Nat.mul_one _).symm
      _ ≤ 2^h*h := Nat.mul_le_mul_left _ positive
  have e1 : 2^h*(h+1) = 2^h*h+2^h := by simp [Nat.mul_add]
  have e2 : (2^h*2)*h = 2^h*h+2^h*h := by
    rw [Nat.mul_assoc, Nat.two_mul, Nat.mul_add]
  omega

/-- If opposite bits occur at each step of an integer-indexed walk, the
    value at any even distance is its initial value. -/
theorem adjacent_alternation (f : Nat → Bool)
    (opp : ∀ n, f n ≠ f (n+1)) (n : Nat) :
    f n = (if n % 2 = 0 then f 0 else ! f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : f (n+1) = !f n := by
      have h := opp n
      cases ha : f n <;> cases hb : f (n+1) <;> simp_all
    change f (n+1) = _
    rw [e, ih]
    by_cases h : n % 2 = 0
    · have hn : (n+1) % 2 ≠ 0 := by omega
      simp [h, hn]
    · have hn : (n+1) % 2 = 0 := by omega
      simp [h, hn]

/-- An odd periodic bit pattern cannot alternate around the entire cycle. -/
theorem odd_has_same (f : Nat → Bool) {D : Nat} (odd : D % 2 = 1)
    (atWrap : f D = f 0) : ∃ n, f n = f (n+1) := by
  apply Classical.byContradiction
  intro no
  have opp n : f n ≠ f (n+1) := fun h => no ⟨n,h⟩
  have e := adjacent_alternation f opp D
  simp [show D % 2 ≠ 0 by omega, atWrap] at e

/-- A nonzero odd cyclic pattern without 11 has a 100 somewhere.
    Index from any occupied position, so f 0 = true. -/
theorem odd_has_one_zero_zero (f : Nat → Bool) {D : Nat} (odd : D % 2 = 1)
    (atWrap : f D = f 0) (start : f 0 = true)
    (no11 : ∀ n, f n = true → f (n+1) = false) :
    ∃ n, f n = true ∧ f (n+1) = false ∧ f (n+2) = false := by
  apply Classical.byContradiction
  intro no
  have next2 (n : Nat) (h : f n = true) : f (n+2) = true := by
    cases he : f (n+2)
    · exact False.elim (no ⟨n, h, no11 n h, he⟩)
    · rfl
  have pairs (i : Nat) : f (2*i) = true ∧ f (2*i+1) = false := by
    induction i with
    | zero => simpa using And.intro start (no11 0 start)
    | succ i ih =>
      have h := next2 (2*i) ih.1
      have eq : 2*(i+1) = 2*i+2 := by omega
      rw [eq]
      exact ⟨h, no11 _ h⟩
  have e : D = 2*(D/2)+1 := by omega
  have ffalse : f D = false := by
    conv => lhs; rw [e]
    exact (pairs (D/2)).2
  rw [atWrap, start] at ffalse
  contradiction

/-- A phase with three or more anchors always has one that avoids two
    specified positions. -/
theorem free_anchor {q ell t x y : Nat} (qp : 0 < q) (three : 3*q ≤ ell)
    (ht : t < q) : ∃ h : Fin ell, h.val % q = t ∧ h.val ≠ x ∧ h.val ≠ y := by
  have r0 : t % q = t := Nat.mod_eq_of_lt ht
  have r1 : (t+q) % q = t := by simp [r0]
  have r2 : (t+q+q) % q = t := by simp [r0]
  by_cases h0 : t ≠ x ∧ t ≠ y
  · exact ⟨⟨t, by omega⟩, r0, h0⟩
  by_cases h1 : t+q ≠ x ∧ t+q ≠ y
  · exact ⟨⟨t+q, by omega⟩, r1, h1⟩
  have e0 : t = x ∨ t = y := by
    by_cases hx : t = x
    · exact Or.inl hx
    · exact Or.inr (Classical.byContradiction (fun hy => h0 ⟨hx,hy⟩))
  have e1 : t+q = x ∨ t+q = y := by
    by_cases hx : t+q = x
    · exact Or.inl hx
    · exact Or.inr (Classical.byContradiction (fun hy => h1 ⟨hx,hy⟩))
  refine ⟨⟨t+q+q, by omega⟩, r2, ?_, ?_⟩ <;>
    dsimp only <;> rcases e0 with ex | ey <;> rcases e1 with fx | fy <;> omega

#print axioms adjacent_alternation
#print axioms odd_has_same
#print axioms odd_has_one_zero_zero
#print axioms free_anchor
#print axioms escape_iff
#print axioms lift_or_decrease
#print axioms phase_update
#print axioms alt_ne_succ
#print axioms excluded_not_gate
#print axioms missing_from_word_normal_form
#print axioms ratio_num_step
end ObstructionKernel
