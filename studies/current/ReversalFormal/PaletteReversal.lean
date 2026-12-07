import ReversalFormal.WeightedProfileEdges

namespace ReversalFormal.AlphabetReversal
section
variable {U V A : Type*} [Fintype U] [Fintype V]

def IndependentMoves (D : Machine (U ⊕ V) A) : Prop :=
  ∀ (e : U ≃ U) (f : V ≃ V), ∃ w, ∀ q, run D q w = Sum.map e f q

def PaletteInvariant (D : Machine (U ⊕ V) A) : Prop :=
  ∀ a, ∃ e : V ≃ V, ∀ v, D.step (.inr v) a = .inr (e v)

noncomputable def copyMap (u : U) (v : V) (q : U ⊕ V) : U ⊕ V := by
  classical
  exact if q = .inl u then .inr v else q

def CrossCopy (D : Machine (U ⊕ V) A) (a : A) (u : U) (v : V) : Prop :=
  ∀ q, D.step q a = copyMap u v q

omit [Fintype U] [Fintype V] in
private theorem palette_word (D : Machine (U ⊕ V) A) (H : PaletteInvariant D)
    (w : List A) : ∃ e : V ≃ V, ∀ v, run D (Sum.inr v) w = .inr (e v) := by
  induction w with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons a w ih =>
    obtain ⟨e,E⟩ := H a
    obtain ⟨f,F⟩ := ih
    refine ⟨e.trans f,fun v => ?_⟩
    change run D (D.step (.inr v) a) w = _
    rw [E,F]
    rfl

private theorem palette_weight_invariant (D : Machine (U ⊕ V) A) (H : PaletteInvariant D)
    (X : Mask (U ⊕ V)) (w : List A) :
    weight (fun v => applyWord D w X (.inr v)) = weight (fun v => X (.inr v)) := by
  obtain ⟨e,E⟩ := palette_word D H w
  apply Fin.ext
  change (support _).card = (support _).card
  rw [support_card,support_card]
  refine Nat.card_congr (Equiv.subtypeEquiv e (fun v => ?_))
  change X (run D (.inr v) w) = true ↔ _
  rw [E]

omit [Fintype U] [Fintype V] in
private theorem arbitrary_copy (D : Machine (U ⊕ V) A)
    (H : IndependentMoves D) {a : A} {u₀ : U} {v₀ : V} (C : CrossCopy D a u₀ v₀)
    (u : U) (v : V) :
    ∃ w, ∀ q, run D q w = copyMap u v q := by
  classical
  let e := Equiv.swap u u₀
  let f := Equiv.swap v v₀
  obtain ⟨w,W⟩ := H e f
  obtain ⟨z,Z⟩ := H e.symm f.symm
  refine ⟨w ++ [a] ++ z,fun q => ?_⟩
  rw [run_append,run_append,W]
  change run D (D.step (Sum.map e f q) a) z = _
  rw [C]
  unfold copyMap
  by_cases h : q = .inl u
  · subst q
    have eu : e u = u₀ := Equiv.swap_apply_left _ _
    have fv : f v = v₀ := Equiv.swap_apply_left _ _
    have hz : f.symm v₀ = v := f.symm_apply_eq.mpr fv.symm
    simp [eu,Z,hz]
  · have N : Sum.map e f q ≠ .inl u₀ := by
      intro eq
      apply h
      have eu : e u = u₀ := Equiv.swap_apply_left _ _
      have E : Sum.map e f q = Sum.map e f (.inl u) := by simpa [eu] using eq
      exact (Equiv.sumCongr e f).injective E
    rw [if_neg N,Z,if_neg h]
    cases q <;> simp

/-- A permanent palette of both bits gives independent writing to the other
block, although the witness has only one cross-copy letter. -/
theorem palette_reach_iff (D : Machine (U ⊕ V) A) (H : IndependentMoves D)
    (J : PaletteInvariant D) {a : A} {u₀ : U} {v₀ : V} (C : CrossCopy D a u₀ v₀)
    (colors : ∀ b : Bool, ∃ v : V, D.final (.inr v) = b)
    (X : Mask (U ⊕ V)) :
    Hit D X ↔ weight (fun v => X (.inr v)) = weight (fun v => D.final (.inr v)) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact palette_weight_invariant D J D.final w
  · intro E
    classical
    obtain ⟨f,F⟩ := equal_weight_permutation (fun v => D.final (.inr v)) (fun v => X (.inr v)) E.symm
    obtain ⟨s,S⟩ := H (Equiv.refl U) f
    let seed := applyWord D s D.final
    have init (v : V) : seed (.inr v) = X (.inr v) := by
      change D.final (run D (.inr v) s) = _
      rw [S]
      exact F v
    have palette (b : Bool) : ∃ v : V, X (.inr v) = b := by
      obtain ⟨v,Vb⟩ := colors b
      refine ⟨f.symm v,?_⟩
      rw [←F,f.apply_symm_apply,Vb]
    have extend (t : Finset U) : ∃ Y, Hit D Y ∧
        (∀ u ∈ t, Y (.inl u) = X (.inl u)) ∧
        (∀ v, Y (.inr v) = X (.inr v)) := by
      induction t using Finset.induction_on with
      | empty => exact ⟨seed,⟨s,rfl⟩,by simp,init⟩
      | @insert u t _ ih =>
        obtain ⟨Y,R,T,VY⟩ := ih
        obtain ⟨v,Vv⟩ := palette (X (.inl u))
        obtain ⟨w,W⟩ := arbitrary_copy D H C u v
        refine ⟨applyWord D w Y,R.word w,?_,?_⟩
        · intro j hj
          change Y (run D (.inl j) w) = _
          rw [W]
          unfold copyMap
          by_cases e : j = u
          · subst j
            simpa using (VY v).trans Vv
          · simpa [e] using T j ((Finset.mem_insert.mp hj).resolve_left e)
        · intro j
          change Y (run D (.inr j) w) = _
          simpa [W,copyMap] using VY j
    obtain ⟨Y,R,T,VY⟩ := extend Finset.univ
    have e : Y = X := by
      funext q
      cases q with
      | inl u => exact T u (Finset.mem_univ _)
      | inr v => exact VY v
    exact e ▸ R

private def paletteFiberEquiv (k : Fin (Fintype.card V+1)) :
    {X : Mask (U ⊕ V) // weight (fun v => X (.inr v)) = k} ≃
      Mask U × {X : Mask V // weight X = k} where
  toFun X := (fun u => X.val (.inl u),⟨fun v => X.val (.inr v),X.prop⟩)
  invFun p := ⟨Sum.elim p.1 p.2.val,p.2.prop⟩
  left_inv X := Subtype.ext (by funext q; cases q <;> rfl)
  right_inv _ := rfl

theorem palette_accessible (D : Machine (U ⊕ V) A) (H : IndependentMoves D)
    {a : A} {u₀ : U} {v₀ : V} (C : CrossCopy D a u₀ v₀)
    (start : ∃ s, D.start = .inl s) : Accessible D := by
  classical
  obtain ⟨s,S⟩ := start
  intro q
  cases q with
  | inl u =>
    obtain ⟨w,W⟩ := H (Equiv.swap s u) (Equiv.refl V)
    exact ⟨w,by rw [S,W]; simp⟩
  | inr v =>
    obtain ⟨w,W⟩ := arbitrary_copy D H C s v
    exact ⟨w,by simp [S,W,copyMap]⟩

theorem palette_separates (D : Machine (U ⊕ V) A) (H : IndependentMoves D)
    (J : PaletteInvariant D) {a : A} {u₀ : U} {v₀ : V} (C : CrossCopy D a u₀ v₀)
    (colors : ∀ b : Bool, ∃ v : V, D.final (.inr v) = b)
    (p q : U ⊕ V) (E : ∀ w, D.final (run D p w) = D.final (run D q w)) : p = q := by
  classical
  have left (u : U) (r : U ⊕ V) (N : .inl u ≠ r)
      (E' : ∀ w, D.final (run D (.inl u) w) = D.final (run D r w)) : False := by
    let X : Mask (U ⊕ V) := fun x => if x = .inl u then !(D.final r) else D.final x
    have P : (fun v : V => X (.inr v)) = (fun v => D.final (.inr v)) := by
      funext v
      simp [X]
    obtain ⟨w,W⟩ := (palette_reach_iff D H J C colors X).mpr (congrArg weight P)
    have J := E' w
    change applyWord D w D.final (.inl u) = applyWord D w D.final r at J
    rw [W] at J
    cases h : D.final r <;> simp [X,N.symm,h] at J
  cases p with
  | inl u =>
    by_contra N
    exact left u q N E
  | inr v =>
    cases q with
    | inl u => exact False.elim (left u (.inr v) (by simp) (fun w => (E w).symm))
    | inr z =>
      congr 1
      by_contra N
      obtain ⟨t,T⟩ := colors (!(D.final (.inr v)))
      have nv : v ≠ t := by
        intro e
        subst t
        cases h : D.final (.inr v) <;> simp [h] at T
      obtain ⟨w,W⟩ := H (Equiv.refl U) (Equiv.swap z t)
      have vfix : Equiv.swap z t v = v := Equiv.swap_apply_of_ne_of_ne N nv
      have R := E w
      rw [W,W] at R
      change D.final (.inr (Equiv.swap z t v)) = D.final (.inr (Equiv.swap z t z)) at R
      rw [vfix,Equiv.swap_apply_left,T] at R
      cases h : D.final (.inr v) <;> simp [h] at R

theorem palette_reversal_exact (D : Machine (U ⊕ V) A) (H : IndependentMoves D)
    (J : PaletteInvariant D) {a : A} {u₀ : U} {v₀ : V} (C : CrossCopy D a u₀ v₀)
    (start : ∃ s, D.start = .inl s)
    (colors : ∀ b : Bool, ∃ v : V, D.final (.inr v) = b) :
    Nat.card (Residual D) =
      2^(Fintype.card U) * (Fintype.card V).choose (weight (fun v => D.final (.inr v))).val := by
  let e := (residualEquiv D (palette_accessible D H C start)).symm.trans
    ((Equiv.subtypeEquivRight (palette_reach_iff D H J C colors)).trans (paletteFiberEquiv _))
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,weightFiber_card]
  simp

/-- Explicit witness; the permutation tuples are letters, plus one copy.
Using adjacent transpositions instead gives the same word hypotheses. -/
noncomputable def paletteMachine (s u : U) (v : V) (F : Mask (U ⊕ V)) :
    Machine (U ⊕ V) (((U ≃ U) × (V ≃ V)) ⊕ Unit) where
  start := .inl s
  step q b := match b with
    | .inl (e,f) => Sum.map e f q
    | .inr () => copyMap u v q
  final := F

theorem paletteMachine_properties (s u : U) (v : V) (F : Mask (U ⊕ V))
    (colors : ∀ b : Bool, ∃ v : V, F (.inr v) = b) :
    let D := paletteMachine s u v F
    Accessible D ∧
      (∀ p q, (∀ w, D.final (run D p w) = D.final (run D q w)) → p = q) ∧
      Nat.card (Residual D) = 2^(Fintype.card U) *
        (Fintype.card V).choose (weight (fun v => F (.inr v))).val := by
  let D := paletteMachine s u v F
  have H : IndependentMoves D := fun e f => ⟨[.inl (e,f)],fun _ => rfl⟩
  have J : PaletteInvariant D := by
    intro a
    rcases a with ⟨e,f⟩|⟨⟩
    · exact ⟨f,fun _ => rfl⟩
    · exact ⟨Equiv.refl _,fun x => by change copyMap u v (.inr x) = _; simp [copyMap]⟩
  have C : CrossCopy D (.inr ()) u v := fun _ => rfl
  exact ⟨palette_accessible D H C ⟨s,rfl⟩,palette_separates D H J C colors,
    palette_reversal_exact D H J C ⟨s,rfl⟩ colors⟩

end
end ReversalFormal.AlphabetReversal
