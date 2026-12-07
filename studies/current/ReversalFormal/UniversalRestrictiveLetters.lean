import ReversalFormal.UniversalLastGate

namespace ReversalFormal
variable {Q : Type u} (D : DFA Q)

def PrefixNormalForm.PermutesCore (F : PrefixNormalForm D) (a : Bool) : Prop :=
  ∃ e : F.CoreState D ≃ F.CoreState D, ∀ x, (e x).val = D.step x.val a

inductive Restriction (A : Type u)
  | zeroAt (x : A)
  | equalAt (x y : A) (hne : x ≠ y)

def Restriction.Allows {A : Type u} : Restriction A → Mask A → Prop
  | .zeroAt x, X => X x = false
  | .equalAt x y _, X => X x = X y

theorem PrefixNormalForm.bad_letter_has_restriction (F : PrefixNormalForm D)
    [Fintype Q] (a : Bool) (h : ¬ F.PermutesCore D a) :
    ∃ c : Restriction (F.CoreState D), ∀ X : Mask Q,
      X F.acceptState = false → X F.sink = false →
      c.Allows (fun x => pre D a X x.val) := by
  classical
  by_cases inside : ∀ x : F.CoreState D,
      D.step x.val a ≠ F.acceptState ∧ D.step x.val a ≠ F.sink
  · let f (x : F.CoreState D) : F.CoreState D := ⟨D.step x.val a,inside x⟩
    have hf : ¬ Function.Injective f := by
      intro H
      have surj := Finite.injective_iff_surjective.mp H
      exact h ⟨Equiv.ofBijective f ⟨H,surj⟩,fun _ => rfl⟩
    obtain ⟨x,y,hxy,hn⟩ : ∃ x y : F.CoreState D, f x=f y ∧ x≠y := by
      unfold Function.Injective at hf
      push Not at hf
      exact hf
    exact ⟨.equalAt x y hn,fun X _ _ =>
      pre_merger D a X (congrArg Subtype.val hxy)⟩
  · push Not at inside
    obtain ⟨x,hx⟩ := inside
    have he : D.step x.val a = F.acceptState ∨ D.step x.val a = F.sink := by
      by_cases k : D.step x.val a = F.acceptState
      · exact Or.inl k
      · exact Or.inr (hx k)
    exact ⟨.zeroAt x,fun X hf hz => F.pre_exit D a X hf hz x.val he⟩

/-- Once the two one-letter seed masks have been separated, every reverse
mask is constrained by the restriction for its actual last letter. -/
theorem PrefixNormalForm.two_bad_letters_restrict (F : PrefixNormalForm D)
    [Fintype Q] (h0 : ¬ F.PermutesCore D false) (h1 : ¬ F.PermutesCore D true) :
    ∃ c0 c1 : Restriction (F.CoreState D), ∀ w : Word, 2 ≤ w.length →
      let X := fun x : F.CoreState D => play D D.final w x.val
      c0.Allows X ∨ c1.Allows X := by
  obtain ⟨c0,h0⟩ := F.bad_letter_has_restriction D false h0
  obtain ⟨c1,h1⟩ := F.bad_letter_has_restriction D true h1
  refine ⟨c0,c1,?_⟩
  intro w hw
  cases er : w.reverse with
  | nil =>
    have he : w.length = 0 := by
      simpa only [List.length_reverse,List.length_nil] using congrArg List.length er
    omega
  | cons a v =>
    have ew : w=v.reverse ++ [a] := by
      have ee := congrArg List.reverse er
      simpa using ee
    have hv : v.reverse ≠ [] := by
      intro h
      rw [ew,h] at hw
      simp at hw
    have co := F.reverse_core D v.reverse hv
    rw [ew,play_append]
    cases a with
    | false => exact Or.inl (h0 _ co.1 co.2)
    | true => exact Or.inr (h1 _ co.1 co.2)

end ReversalFormal
