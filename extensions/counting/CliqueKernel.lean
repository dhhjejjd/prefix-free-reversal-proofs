import Std

namespace CliqueKernel
universe u

inductive Walk {A : Type u} (edge : A → A → Prop) (source : A) : A → Prop
  | here : Walk edge source source
  | step {x y} : Walk edge source x → edge x y → Walk edge source y

theorem walk_trans {A : Type u} {edge : A → A → Prop} {x y z : A}
    (p : Walk edge x y) (q : Walk edge y z) : Walk edge x z := by
  induction q with
  | here => exact p
  | step _ e ih => exact Walk.step ih e

theorem walk_reverse {A : Type u} {edge : A → A → Prop}
    (symm : ∀ {u v}, edge u v → edge v u)
    {x y : A} (p : Walk edge x y) : Walk edge y x := by
  induction p with
  | here => exact Walk.here
  | @step u v _ e ih =>
    exact walk_trans (Walk.step (Walk.here : Walk edge v v) (symm e)) ih

/-- A selected vertex with even one selected neighbor must include ALL
its neighbors. This is precisely the one-cycle-on-complement condition
at the level of support sets. -/
def ClosedOnEdge {A : Type u} (edge : A → A → Prop) (B : A → Prop) : Prop :=
  ∀ ⦃x y z⦄, B x → B y → edge x y → edge x z → B z

theorem fills_component {A : Type u} {edge : A → A → Prop}
    (symm : ∀ {u v}, edge u v → edge v u)
    (B : A → Prop) (closed : ClosedOnEdge edge B)
    {x y z : A} (hx : B x) (hy : B y) (e : edge x y)
    (p : Walk edge x z) : B z := by
  have p' : B z ∧ ∃ w, B w ∧ edge z w := by
    induction p with
    | here => exact ⟨hx, y, hy, e⟩
    | @step a b _ ab ih =>
      obtain ⟨ha,w,hw,aw⟩ := ih
      exact ⟨closed ha hw aw ab, a, ha, symm ab⟩
  exact p'.1

def Covered {A : Type u} (edge : A → A → Prop) (I : A → Prop) : Prop :=
  ∃ B : A → Prop, ClosedOnEdge edge B ∧
    (∃ z, ¬ B z) ∧ (∀ x, I x → B x)

/-- Full abstract characterization of downward coverage, without
assuming a connected graph or finite cardinal arithmetic. -/
theorem covered_iff_component_independent {A : Type u} (edge : A → A → Prop)
    (symm : ∀ {u v}, edge u v → edge v u)
    (nonisolated : ∀ z, ∃ w, edge z w)
    (I : A → Prop) :
    Covered edge I ↔
    ∃ z, ∀ ⦃x y⦄, I x → I y → Walk edge z x → ¬ edge x y := by
  constructor
  · rintro ⟨B, closed, ⟨z,hz⟩, sub⟩
    refine ⟨z, ?_⟩
    intro x y hx hy reach e
    exact hz (fills_component symm B closed (sub x hx) (sub y hy) e
      (walk_reverse symm reach))
  · rintro ⟨z,indep⟩
    let B : A → Prop := fun x => ¬ Walk edge z x ∨ I x
    have proper : ∃ t, ¬ B t := by
      by_cases yes : I z
      · obtain ⟨w, zw⟩ := nonisolated z
        have nw : ¬ I w := fun hw => indep yes hw (Walk.here : Walk edge z z) zw
        have rw : Walk edge z w := Walk.step Walk.here zw
        exact ⟨w, fun wh => wh.elim (fun n => n rw) nw⟩
      · exact ⟨z, fun hz => hz.elim (fun n => n Walk.here) yes⟩
    refine ⟨B, ?_, proper, fun _ hx => Or.inr hx⟩
    intro x y t hx hy e f
    apply Or.inl
    intro rt
    have rx : Walk edge z x := Walk.step rt (symm f)
    have ry : Walk edge z y := Walk.step rx e
    have ix : I x := hx.elim (fun no => False.elim (no rx)) id
    have iy : I y := hy.elim (fun no => False.elim (no ry)) id
    exact indep ix iy rx e

/-- Connected specialization: coverage is exactly independence. -/
theorem connected_covered_iff {A : Type u} (edge : A → A → Prop)
    (symm : ∀ {u v}, edge u v → edge v u)
    (nonisolated : ∀ z, ∃ w, edge z w)
    (connected : ∀ z x, Walk edge z x)
    (base : A) (I : A → Prop) :
    Covered edge I ↔ ∀ ⦃x y⦄, I x → I y → ¬ edge x y := by
  rw [covered_iff_component_independent edge symm nonisolated]
  constructor
  · rintro ⟨z, hz⟩ x y hx hy
    exact hz hx hy (connected z x)
  · intro hi
    refine ⟨base, ?_⟩
    intro x y hx hy _
    exact hi hx hy

/-- The B2 uniqueness property for numerical labels. -/
def B2 {A : Type u} (t : A → Int) : Prop :=
  ∀ i j k l, t i + t j = t k + t l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

theorem reflected_edges_inconsistent {A : Type u} (t : A → Int) (unique : B2 t)
    (i j k r r' : A) (jk : j ≠ k) (rj : r ≠ j) (_r'k : r' ≠ k) :
    t i + t j - t r ≠ t i + t k - t r' := by
  intro eq
  have eq' : t j + t r' = t k + t r := by omega
  rcases unique j r' k r eq' with ⟨h,_⟩ | ⟨h,_⟩
  · exact jk h
  · exact rj h.symm

theorem reflected_and_positive_inconsistent {A : Type u} (t : A → Int) (unique : B2 t)
    (i j r r' : A) (ri : r ≠ i) (rj : r ≠ j) :
    t i + t j - t r ≠ t r' := by
  intro eq
  have eq' : t i + t j = t r + t r' := by omega
  rcases unique i j r r' eq' with ⟨h,_⟩ | ⟨_,h⟩
  · exact ri h.symm
  · exact rj h.symm

theorem two_slots {A : Type u} {x y a b : A}
    (p : [x,y].Perm [a,b]) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have h : x ∈ [a,b] := p.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst a
    have py := p.cons_inv
    exact Or.inl ⟨rfl, by simpa using py.mem_iff.mp (by simp : y ∈ [y])⟩
  · subst b
    have py := (p.trans (List.Perm.swap x a [])).cons_inv
    exact Or.inr ⟨rfl, by simpa using py.mem_iff.mp (by simp : y ∈ [y])⟩

/-- Three balanced nonloop directed edges form a directed 3-cycle, in
one of the two possible cyclic orders. -/
theorem three_balanced_edges {A : Type u} {a b c x y z : A}
    (balanced : [x,y,z].Perm [a,b,c])
    (ea : x ≠ a) (eb : y ≠ b) (ec : z ≠ c) :
    (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b) := by
  have hx : x ∈ [a,b,c] := balanced.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · exact False.elim (ea h)
  · subst x
    have q := (balanced.trans (List.Perm.swap b a [c])).cons_inv
    rcases two_slots q with ⟨_,k⟩ | ⟨h,k⟩
    · exact False.elim (ec k)
    · exact Or.inl ⟨rfl,h,k⟩
  · subst x
    have perm : [a,b,c].Perm [c,a,b] :=
      ((List.Perm.swap c b []).cons a).trans (List.Perm.swap c a [b])
    have q := (balanced.trans perm).cons_inv
    rcases two_slots q with ⟨h,k⟩ | ⟨h,_⟩
    · exact Or.inr ⟨rfl,h,k⟩
    · exact False.elim (eb h)

/-- Exact integer postprocessing of the one oracle answer: first discard
known low-degree coefficients, then divide by their common multiplier. -/
theorem remove_known_terms (low multiplier payload : Nat) (positive : 0 < multiplier) :
    (low + multiplier * payload - low) / multiplier = payload := by
  have e : low + multiplier * payload - low = multiplier * payload := by omega
  rw [e, Nat.mul_comm, Nat.mul_div_left _ positive]

def radixValue (s : Nat) : List Nat → Nat
  | [] => 0
  | x :: tail => x + s * radixValue s tail

def radixDigits (s : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, v => (v % s) :: radixDigits s n (v / s)

/-- No carries: positional extraction recovers every coefficient,
uniformly for lists of any length. -/
theorem radix_roundtrip (s : Nat) (pos : 0 < s) (coeffs : List Nat)
    (bound : ∀ x ∈ coeffs, x < s) :
    radixDigits s coeffs.length (radixValue s coeffs) = coeffs := by
  induction coeffs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x<s := bound x (by simp)
    have hxs : ∀ a ∈ xs, a<s := fun a ha => bound a (by simp [ha])
    change (x+s*radixValue s xs)%s :: radixDigits s xs.length
      ((x+s*radixValue s xs)/s) = x::xs
    have mod : (x+s*radixValue s xs)%s=x := by simp [Nat.add_mod, Nat.mod_eq_of_lt hx]
    have div : (x+s*radixValue s xs)/s=radixValue s xs := by
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [mod,div,ih hxs]

#print axioms fills_component
#print axioms covered_iff_component_independent
#print axioms connected_covered_iff
#print axioms reflected_edges_inconsistent
#print axioms reflected_and_positive_inconsistent
#print axioms three_balanced_edges
#print axioms remove_known_terms
#print axioms radix_roundtrip
end CliqueKernel
