import ReversalFormal.UniversalNormalForm

namespace ReversalFormal

theorem suffix_powers (p : Bool) (w : Word) :
    (∃ j, w = List.replicate j p) ∨
      ∃ v j, w = v ++ (!p) :: List.replicate j p := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons a w ih =>
    rcases ih with ⟨j,rfl⟩|⟨v,j,rfl⟩
    · cases a <;> cases p
      · exact Or.inl ⟨j+1,rfl⟩
      · exact Or.inr ⟨[],j,rfl⟩
      · exact Or.inr ⟨[],j,rfl⟩
      · exact Or.inl ⟨j+1,rfl⟩
    · exact Or.inr ⟨a::v,j,rfl⟩

section
variable {Q : Type u} (D : DFA Q)

abbrev SpinKeepsCore (F : PrefixNormalForm D) (p : Bool) :=
  ∀ (x : F.CoreState D), D.step x.val p ≠ F.acceptState

theorem PrefixNormalForm.pre_spin_zero (F : PrefixNormalForm D) (p : Bool)
    (h : SpinKeepsCore D F p) : pre D p D.final = fun _ => false := by
  funext a
  change D.final (D.step a p) = false
  have s : F.sink ≠ F.acceptState := F.different.symm
  have t : D.step a p ≠ F.acceptState := by
    by_cases ha : a=F.acceptState
    · simpa [ha,F.afterFinal] using s
    by_cases hz : a=F.sink
    · simpa [hz,F.sinkLoop] using s
    exact h ⟨a,ha,hz⟩
  cases he : D.final (D.step a p) with
  | false => rfl
  | true => exact (t ((F.uniqueFinal _).1 he)).elim

theorem play_zero (w : Word) :
    play D (fun _ => false) w = fun _ => false := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem PrefixNormalForm.suffix_summary (F : PrefixNormalForm D) (p : Bool)
    (hp : SpinKeepsCore D F p) (w : Word) :
    play D D.final w = D.final ∨ play D D.final w = (fun _ => false) ∨
    (∃ j, play D D.final w = play D (pre D (!p) D.final) (List.replicate j p)) ∨
    ∃ (X : Reached D) (j : Nat),
      X.val F.acceptState = false ∧ X.val F.sink = false ∧
      play D D.final w = play D (pre D (!p) X.val) (List.replicate j p) := by
  obtain ⟨j,rfl⟩|⟨v,j,rfl⟩ := suffix_powers p w
  · cases j with
    | zero => exact Or.inl rfl
    | succ j =>
      right; left
      rw [List.replicate_succ,play_cons,F.pre_spin_zero D p hp,play_zero]
  · cases v with
    | nil => exact Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))
    | cons a v =>
      have h := F.reverse_core D (a::v) (by simp)
      let x : Reached D := ⟨play D D.final (a::v), ⟨a::v,rfl⟩⟩
      exact Or.inr (Or.inr (Or.inr ⟨x,j,h.1,h.2,by rw [play_append]; rfl⟩))

theorem pre_merger (a : Bool) (X : Mask Q) {x y : Q}
    (e : D.step x a = D.step y a) : pre D a X x = pre D a X y :=
  congrArg X e

theorem PrefixNormalForm.pre_exit (F : PrefixNormalForm D) (a : Bool)
    (X : Mask Q) (hf : X F.acceptState = false) (hz : X F.sink = false)
    (x : Q) (hx : D.step x a = F.acceptState ∨ D.step x a = F.sink) :
    pre D a X x = false := by
  change X (D.step x a) = false
  rcases hx with hx|hx
  · rwa [hx]
  · rwa [hx]

end
end ReversalFormal
