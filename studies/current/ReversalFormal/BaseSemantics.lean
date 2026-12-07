import Std

namespace ReversalFormal

universe u

structure ProofIso (A B : Type u) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

structure DFA (Q : Type u) where
  start : Q
  step : Q → Bool → Q
  final : Q → Bool

abbrev Word := List Bool
abbrev Lang := Word → Bool

def run (D : DFA Q) (q : Q) : Word → Q
  | [] => q
  | a :: w => run D (D.step q a) w

@[simp] theorem run_nil (D : DFA Q) (q : Q) : run D q [] = q := rfl
@[simp] theorem run_cons (D : DFA Q) (q : Q) (a : Bool) (w : Word) :
    run D q (a :: w) = run D (D.step q a) w := rfl

theorem run_append (D : DFA Q) (q : Q) (u v : Word) :
    run D q (u ++ v) = run D (run D q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (D.step q a)

def accepts (D : DFA Q) : Lang := fun w => D.final (run D D.start w)
def reverseLang (L : Lang) : Lang := fun w => L w.reverse

def derivative (L : Lang) (u : Word) : Lang := fun v => L (u ++ v)
def Residuals (L : Lang) := { R : Lang // ∃ u : Word, derivative L u = R }

def accessible (D : DFA Q) : Prop := ∀ q, ∃ w, run D D.start w = q

def separation (D : DFA Q) : Prop :=
  ∀ q r, (∀ w, D.final (run D q w) = D.final (run D r w)) → q = r

def prefixFree (L : Lang) : Prop :=
  ∀ u v, L u = true → L (u ++ v) = true → v = []

abbrev Mask (Q : Type u) := Q → Bool

def pre (D : DFA Q) (a : Bool) (X : Mask Q) : Mask Q :=
  fun q => X (D.step q a)

def play (D : DFA Q) (X : Mask Q) (w : Word) : Mask Q :=
  List.foldl (fun Y a => pre D a Y) X w

@[simp] theorem play_nil (D : DFA Q) (X : Mask Q) : play D X [] = X := rfl
@[simp] theorem play_cons (D : DFA Q) (X : Mask Q) (a : Bool) (w : Word) :
    play D X (a :: w) = play D (pre D a X) w := rfl

theorem play_append (D : DFA Q) (X : Mask Q) (u v : Word) :
    play D X (u ++ v) = play D (play D X u) v := by
  induction u generalizing X with
  | nil => rfl
  | cons a u ih => exact ih (pre D a X)

theorem play_spec (D : DFA Q) (X : Mask Q) (w : Word) (q : Q) :
    play D X w q = X (run D q w.reverse) := by
  induction w generalizing X with
  | nil => rfl
  | cons a u ih =>
    rw [play_cons, ih, List.reverse_cons, run_append]
    rfl

abbrev Reached (D : DFA Q) := { X : Mask Q // ∃ w : Word, play D D.final w = X }

def rightLang (D : DFA Q) (q : Q) : Lang := fun w => D.final (run D q w)

theorem orig_derivative (D : DFA Q) (w : Word) :
    derivative (accepts D) w = rightLang D (run D D.start w) := by
  funext v
  exact congrArg D.final (run_append D D.start w v)

/-- Original minimal DFA semantics: two maps with mutual inverse, all
hypotheses being precisely ordinary access/separation of real words. -/
noncomputable def originalEquiv (D : DFA Q)
    (acc : accessible D) (sep : separation D) :
    ProofIso Q (Residuals (accepts D)) where
  toFun q := ⟨rightLang D q, by
    obtain ⟨w, hw⟩ := acc q
    exact ⟨w, (orig_derivative D w).trans (congrArg (rightLang D) hw)⟩⟩
  invFun r := run D D.start (Classical.choose r.2)
  left_inv q := by
    apply sep
    intro w
    have e := Classical.choose_spec ((show Residuals (accepts D) from ⟨rightLang D q, by
      obtain ⟨u, hu⟩ := acc q
      exact ⟨u, (orig_derivative D u).trans (congrArg (rightLang D) hu)⟩⟩).2)
    rw [orig_derivative] at e
    exact congrFun e w
  right_inv r := by
    apply Subtype.ext
    exact (orig_derivative D _).symm.trans (Classical.choose_spec r.2)

def observed (D : DFA Q) (X : Mask Q) : Lang :=
  fun w => X (run D D.start w.reverse)

theorem reverse_derivative (D : DFA Q) (w : Word) :
    derivative (reverseLang (accepts D)) w = observed D (play D D.final w) := by
  funext v
  unfold derivative reverseLang accepts observed
  rw [play_spec, List.reverse_append, run_append]

theorem observed_injective (D : DFA Q) (acc : accessible D) :
    Function.Injective (observed D) := by
  intro X Y h
  funext q
  obtain ⟨w, hw⟩ := acc q
  have c := congrFun h w.reverse
  simpa [observed, hw] using c

/-- Reversed DFA semantics: no reachability of abstract masks is assumed.
The type on the left contains exactly masks reached by actual words. -/
noncomputable def reversedEquiv (D : DFA Q) (acc : accessible D) :
    ProofIso (Reached D) (Residuals (reverseLang (accepts D))) where
  toFun X := ⟨observed D X.1, by
    obtain ⟨u, hu⟩ := X.2
    exact ⟨u, (reverse_derivative D u).trans (congrArg (observed D) hu)⟩⟩
  invFun R := ⟨play D D.final (Classical.choose R.2), ⟨Classical.choose R.2, rfl⟩⟩
  left_inv X := by
    apply Subtype.ext
    apply observed_injective D acc
    have e := Classical.choose_spec ((show Residuals (reverseLang (accepts D)) from
      ⟨observed D X.1, by
        obtain ⟨u, hu⟩ := X.2
        exact ⟨u, (reverse_derivative D u).trans (congrArg (observed D) hu)⟩⟩).2)
    rw [reverse_derivative] at e
    exact e
  right_inv R := by
    apply Subtype.ext
    exact (reverse_derivative D _).symm.trans (Classical.choose_spec R.2)

end ReversalFormal
