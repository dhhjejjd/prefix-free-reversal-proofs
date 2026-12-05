import Std
/- Canonical right languages: no accessibility or separation axiom is
   assumed of an input automaton. The main bijection works without finiteness. -/
namespace CanonicalReversal

abbrev Lang (A : Type) := List A → Prop
def after (L : Lang A) (u : List A) : Lang A := fun v => L (u ++ v)
def rev (L : Lang A) : Lang A := fun v => L v.reverse
def State (L : Lang A) := {P : Lang A // ∃ u, after L u = P}
def state (L : Lang A) (u : List A) : State L := ⟨after L u,u,rfl⟩
def epsilon : Lang A := fun w => w = []
def empty : Lang A := fun _ => False
def PrefixFree (L : Lang A) := ∀ u v, L u → L (u++v) → v = []
def Core (L : Lang A) := {q : State L // q.val ≠ epsilon ∧ q.val ≠ empty}

structure Machine (A Q : Type) where
  initial : Q
  step : Q → A → Q
  final : Q → Prop

def read (D : Machine A Q) (q : Q) (w : List A) := w.foldl D.step q
def accepts (D : Machine A Q) : Lang A := fun w => D.final (read D D.initial w)
def residualMachine (L : Lang A) : Machine A (State L) where
  initial := state L []
  step := fun q c => ⟨after q.val [c], by
    obtain ⟨u,hu⟩ := q.property
    exact ⟨u++[c], by funext v; simp [after,← hu,List.append_assoc]⟩⟩
  final := fun q => q.val []

theorem read_residual (L : Lang A) (q : State L) (w : List A) :
    (read (residualMachine L) q w).val = after q.val w := by
  induction w generalizing q with
  | nil => funext v; rfl
  | cons a w ih =>
    change (read _ ((residualMachine L).step q a) w).val = _
    rw [ih]
    funext v
    rfl

theorem recognizes (L : Lang A) : accepts (residualMachine L) = L := by
  funext w
  change (read (residualMachine L) _ w).val [] = _
  rw [read_residual]
  simp [residualMachine, state, after]

noncomputable def representative {L : Lang A} (q : State L) : List A := Classical.choose q.property
theorem represents (q : State L) : after L (representative q) = q.val :=
  Classical.choose_spec q.property

-- For every machine recognizing L, choose words for right languages.
-- Reading these words gives an injection. Finiteness is only needed to
-- turn this statement into an inequality between natural numbers.
theorem lower_bound (D : Machine A Q) (L : Lang A) (recognizesL : accepts D = L) :
    Function.Injective (fun q : State L => read D D.initial (representative q)) := by
  intro q p same
  apply Subtype.ext
  rw [← represents q, ← represents p]
  funext v
  unfold after
  apply (congrFun recognizesL _).symm.trans
  apply Eq.trans _ (congrFun recognizesL _)
  change D.final (read D D.initial (representative q ++ v)) =
    D.final (read D D.initial (representative p ++ v))
  change read D D.initial (representative q) = read D D.initial (representative p) at same
  unfold read at *
  simp only [List.foldl_append,same]

theorem accepting_residual (L : Lang A) (free : PrefixFree L) (q : State L) (acc : q.val []) :
    q.val = epsilon := by
  obtain ⟨u,hu⟩ := q.property
  rw [← hu] at acc ⊢
  change L (u++[]) at acc
  simp only [List.append_nil] at acc
  funext v
  apply propext
  exact ⟨fun h => free u v acc h, fun h => by change v = [] at h; simpa [after,h] using acc⟩

theorem terminal_and_sink (L : Lang A) (free : PrefixFree L)
    (word : ∃ u, L u) (letter : A) :
    (∃ f : State L, f.val = epsilon) ∧ (∃ d : State L, d.val = empty) := by
  obtain ⟨u,hu⟩ := word
  have hf : (state L u).val = epsilon :=
    accepting_residual L free _ (by simpa [state,after] using hu)
  refine ⟨⟨_,hf⟩, state L (u++[letter]),?_⟩
  funext v
  apply propext
  change L ((u++[letter])++v) ↔ False
  rw [List.append_assoc]
  exact ⟨fun h => by have bad := free u ([letter]++v) hu h; simp at bad, False.elim⟩

def column (L : Lang A) (w : List A) (q : Core L) := q.val.val w

theorem mirror (L : Lang A) (w v : List A) :
    after (rev L) w.reverse v = after L v.reverse w := by
  simp [after,rev,List.reverse_append]

-- Exact equivalence criterion for every pair of nonempty words.
theorem same_column (L : Lang A) (u v : List A) (hu : u ≠ []) (hv : v ≠ []) :
    after (rev L) u.reverse = after (rev L) v.reverse ↔ column L u = column L v := by
  constructor
  · intro eq
    funext q
    obtain ⟨t,ht⟩ := q.val.property
    have e := congrFun eq t.reverse
    simpa [mirror,column,← ht] using e
  · intro eq
    funext t
    rw [mirror,mirror]
    let q := state L t.reverse
    change q.val u = q.val v
    by_cases f : q.val = epsilon
    · simp [f,epsilon,hu,hv]
    by_cases d : q.val = empty
    · simp [d,empty]
    exact congrFun eq ⟨q,f,d⟩

theorem initial_separate (L : Lang A) (free : PrefixFree L) (word : ∃ w, L w)
    (v : List A) (hv : v ≠ []) : after (rev L) [] ≠ after (rev L) v.reverse := by
  obtain ⟨u,hu⟩ := word
  intro eq
  have e := congrFun eq u.reverse
  have bad : L (u++v) := by simpa [after,rev,List.reverse_append] using
    (Eq.mp e (by simpa [after,rev] using hu))
  exact hv (free u v hu bad)

def Supports (L : Lang A) := {S : Core L → Prop // ∃ w, w ≠ [] ∧ column L w = S}
noncomputable def supportWord {L : Lang A} (S : Supports L) : List A := Classical.choose S.property
theorem supportSpec (S : Supports L) : supportWord S ≠ [] ∧ column L (supportWord S) = S.val :=
  Classical.choose_spec S.property

def encodeWord (L : Lang A) (w : List A) : Unit ⊕ Supports L :=
  if h : w = [] then .inl () else .inr ⟨column L w,w,h,rfl⟩

theorem encode_eq (L : Lang A) (free : PrefixFree L) (ne : ∃ w, L w) (u v : List A) :
    encodeWord L u = encodeWord L v ↔ after (rev L) u.reverse = after (rev L) v.reverse := by
  classical
  by_cases a : u = [] <;> by_cases b : v = []
  · simp [a,b]
  · simp [encodeWord,a,b,initial_separate L free ne v b]
  · simp [encodeWord,a,b,Ne.symm (initial_separate L free ne u a)]
  · simp only [encodeWord,a,b,↓reduceDIte]
    constructor
    · intro e
      exact (same_column L u v a b).mpr (congrArg Subtype.val (Sum.inr.inj e))
    · intro e
      exact congrArg Sum.inr (Subtype.ext ((same_column L u v a b).mp e))

structure Bijection (X Y : Type) where
  toFun : X → Y
  fromFun : Y → X
  left_inv : ∀ x, fromFun (toFun x) = x
  right_inv : ∀ y, toFun (fromFun y) = y

noncomputable def decode (L : Lang A) : Unit ⊕ Supports L → State (rev L)
  | .inl _ => state (rev L) []
  | .inr S => state (rev L) (supportWord S).reverse

theorem decode_word (L : Lang A) (w : List A) :
    decode L (encodeWord L w) = state (rev L) w.reverse := by
  classical
  by_cases h : w = []
  · simp [encodeWord,h,decode]
  · let S : Supports L := ⟨column L w,w,h,rfl⟩
    simp only [encodeWord,h,↓reduceDIte,decode]
    apply Subtype.ext
    exact (same_column L (supportWord S) w (supportSpec S).1 h).mpr (supportSpec S).2

noncomputable def decomposition (L : Lang A) (free : PrefixFree L) (ne : ∃ w, L w) :
    Bijection (State (rev L)) (Unit ⊕ Supports L) where
  toFun q := encodeWord L (representative q).reverse
  fromFun := decode L
  left_inv q := by
    rw [decode_word,List.reverse_reverse]
    exact Subtype.ext (represents q)
  right_inv y := by
    have restore (w : List A) :
        encodeWord L (representative (state (rev L) w.reverse)).reverse = encodeWord L w := by
      apply (encode_eq L free ne _ _).mpr
      rw [List.reverse_reverse]
      exact represents _
    cases y with
    | inl u =>
      change encodeWord L (representative (state (rev L) [])).reverse = _
      cases u
      exact restore []
    | inr s =>
      change encodeWord L (representative (state (rev L) (supportWord s).reverse)).reverse = _
      rw [restore]
      simp only [encodeWord,(supportSpec s).1,↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (supportSpec s).2)

#print axioms decomposition
#print axioms lower_bound
#print axioms terminal_and_sink
end CanonicalReversal
