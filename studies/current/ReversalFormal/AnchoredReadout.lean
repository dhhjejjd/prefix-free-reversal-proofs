import ReversalFormal.SingleReadoutReversal

namespace ReversalFormal.AlphabetReversal

variable {R C : Type*}

def adjOnes (ρ : Equiv.Perm R) (X : Mask R) (r : R) : Prop :=
  X r=true ∧ X (ρ r)=true

abbrev Prototypes (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) :=
  {Y : Mask R // ∃ j, Y=readerPhase ρ σ sample seed 0 j}

theorem shifted_has_marker (ρ : Equiv.Perm R) (X : Mask R) (r₀ : R)
    (H : ∀ r, adjOnes ρ X r ↔ r=r₀) (i : Nat) (r : R) :
    adjOnes ρ (fun q => X ((ρ^i) q)) r ↔ r=(ρ^i).symm r₀ := by
  have P : (ρ^i) (ρ r)=ρ ((ρ^i) r) := by
    have q : ρ^i * ρ = ρ * ρ^i := (Commute.refl ρ).pow_left i
    exact congrArg (fun e : Equiv.Perm R => e r) q
  change X ((ρ^i) r)=true ∧ X ((ρ^i) (ρ r))=true ↔ _
  rw [P,←adjOnes,H]
  exact ⟨fun E => (ρ^i).injective (E.trans ((ρ^i).apply_symm_apply _).symm),
    fun E => E.symm ▸ (ρ^i).apply_symm_apply _⟩

/-- A unique adjacent pair of ones is a reset-free way to make every
reader rotation have a unique canonical source pattern. -/
noncomputable def anchoredReaderEquiv (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (r₀ : R) (period : Nat) (pos : 0<period)
    (norm : ∀ i : Nat, ρ^i=ρ^(i%period))
    (phaseInj : Function.Injective (fun i : Fin period => (ρ^i.val).symm r₀))
    (marker : ∀ j r, adjOnes ρ (readerPhase ρ σ sample seed 0 j) r ↔ r=r₀) :
    Fin period × Prototypes ρ σ sample seed ≃ NonzeroReaderSet ρ σ sample seed := by
  classical
  let f (z : Fin period × Prototypes ρ σ sample seed) : NonzeroReaderSet ρ σ sample seed := by
    let Y : Mask R := fun r => z.2.val ((ρ^z.1.val) r)
    refine ⟨Y,?_⟩
    obtain ⟨j,J⟩ := z.2.prop
    have marked : ∀ r, adjOnes ρ Y r ↔ r=(ρ^z.1.val).symm r₀ :=
      fun r => shifted_has_marker ρ z.2.val r₀ (J.symm ▸ marker j) _ r
    have NZ : ∃ r, Y r=true := ⟨_,((marked _).mpr rfl).1⟩
    have W : Y=readerPhase ρ σ sample seed z.1.val j := by
      funext r
      change z.2.val ((ρ^z.1.val) r)=_
      rw [J]
      simp [readerPhase]
    exact ⟨NZ,⟨z.1.val,j,W⟩⟩
  have I : Function.Injective f := by
    rintro ⟨i,X⟩ ⟨j,Y⟩ E
    have U := congrArg Subtype.val E
    change (fun r => X.val ((ρ^i.val) r))=(fun r => Y.val ((ρ^j.val) r)) at U
    obtain ⟨a,A⟩ := X.prop
    obtain ⟨b,B⟩ := Y.prop
    have M := shifted_has_marker ρ X.val r₀ (A.symm ▸ marker a) i.val ((ρ^i.val).symm r₀)
    have N := shifted_has_marker ρ Y.val r₀ (B.symm ▸ marker b) j.val ((ρ^i.val).symm r₀)
    have ij : i=j := phaseInj (N.mp (U ▸ M.mpr rfl))
    subst j
    have eq : X=Y := by
      apply Subtype.ext
      funext r
      have W := congrFun U ((ρ^i.val).symm r)
      simpa only [Equiv.apply_symm_apply] using W
    exact congrArg (Prod.mk i) eq
  have S : Function.Surjective f := by
    intro X
    obtain ⟨i,j,J⟩ := X.prop.2
    let k : Fin period := ⟨i%period,Nat.mod_lt i pos⟩
    refine ⟨⟨k,⟨_,⟨j,rfl⟩⟩⟩,Subtype.ext ?_⟩
    funext r
    rw [J]
    change readerPhase ρ σ sample seed 0 j ((ρ^k.val) r)=readerPhase ρ σ sample seed i j r
    simp [readerPhase,k,←norm i]
  exact Equiv.ofBijective f ⟨I,S⟩

theorem anchored_readout_count [Fintype R] [Fintype C]
    (rStart : R) (ρ : Equiv.Perm R) (σ : Equiv.Perm C)
    (sample : R → C) (seed : Mask C) (r₀ : R) (period : Nat) (pos : 0<period)
    (norm : ∀ i : Nat, ρ^i=ρ^(i%period))
    (phaseInj : Function.Injective (fun i : Fin period => (ρ^i.val).symm r₀))
    (marker : ∀ j r, adjOnes ρ (readerPhase ρ σ sample seed 0 j) r ↔ r=r₀)
    (A : Accessible (readoutDFA rStart ρ σ sample seed)) (S : ∃ c, seed c=true) :
    Nat.card (Residual (readoutDFA rStart ρ σ sample seed)) =
      1+Nat.card (ClockOrbit σ seed)+period*Nat.card (Prototypes ρ σ sample seed) := by
  rw [readout_reversal_count _ _ _ _ _ A S,
    ←Nat.card_congr (anchoredReaderEquiv ρ σ sample seed r₀ period pos norm phaseInj marker),
    Nat.card_prod,Nat.card_fin]

/-- A bounded remainder cannot affect either the extracted coefficient
or a comparison against its matching threshold. -/
theorem recover_leading_count (S L K : Nat) (unit : Nat) (small : L<unit) :
    (S*unit+L)/unit=S ∧ (K*unit≤S*unit+L ↔ K≤S) := by
  have D := Nat.div_eq_of_lt_le (n:=unit) (k:=S) (m:=S*unit+L)
    (by omega) (by rw [Nat.add_mul]; simp; omega)
  refine ⟨D,?_⟩
  constructor
  · intro H
    by_contra! N
    have A := Nat.mul_le_mul_right unit (show S+1≤K by omega)
    rw [Nat.add_mul,Nat.one_mul] at A
    omega
  · intro H
    exact (Nat.mul_le_mul_right unit H).trans (Nat.le_add_right ..)

end ReversalFormal.AlphabetReversal
