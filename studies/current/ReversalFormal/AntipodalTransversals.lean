import ReversalFormal.PureCosetFamily

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

private def orderTwoSubgroup {A : Type*} [AddCommGroup A] (δ : A) (half : δ+δ=0) :
    AddSubgroup A where
  carrier := {z | z=0 ∨ z=δ}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [half]
  neg_mem' := by
    rintro _ (rfl|rfl)
    · exact Or.inl (neg_zero)
    · exact Or.inr (eq_neg_of_add_eq_zero_left half).symm

/-- A transversal picking one antipodal point from every pair is valid
whenever the two successors differ by the same involution. -/
theorem antipodal_count {m : Nat} [NeZero m] (s t : ZMod m)
    (hne : s≠t) (half : (t-s)+(t-s)=0) :
    1+2^(m/2) ≤ Nat.card (CircularCuts s t) := by
  classical
  let δ := t-s
  have ne : δ≠0 := fun h => hne (sub_eq_zero.1 h).symm
  have hδ : δ+δ=0 := half
  let H := orderTwoSubgroup δ half
  let a : H := ⟨δ,Or.inr rfl⟩
  let Q := ZMod m ⧸ H
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  letI : Fintype Q := Fintype.ofFinite _
  let fill (X : Q → Bool) : Finset (ZMod m) :=
    Finset.univ.filter (fun z => (offset H z).val = if X (qMap H z) then δ else 0)
  have mem (X : Q → Bool) (z : ZMod m) :
      z∈fill X ↔ (offset H z).val = if X (qMap H z) then δ else 0 := by
    simp only [fill,Finset.mem_filter,Finset.mem_univ,true_and]
  have toggle (X : Q → Bool) (z : ZMod m) :
      z∈fill X ↔ z+δ∉fill X := by
    rw [mem,mem]
    have e := q_add_offset H z a
    have e2 := offset_add H z a
    change qMap H (z+δ)=qMap H z at e
    change offset H (z+δ)=offset H z+a at e2
    rw [e,e2]
    have ch : (offset H z).val=0 ∨ (offset H z).val=δ := (offset H z).prop
    change (offset H z).val = (if X (qMap H z) then δ else 0) ↔
      ¬(offset H z).val+δ = (if X (qMap H z) then δ else 0)
    cases h : X (qMap H z) <;> rcases ch with ch|ch <;>
      simp_all [ne,Ne.symm ne,hδ]
  have val (X : Q → Bool) : CircularValid s t (fill X) := by
    intro z _
    have H := toggle X (z+s)
    have e : z+s+δ=z+t := by unfold δ; rw [add_assoc,add_comm s (t-s),sub_add_cancel]
    rwa [e] at H
  have notempty (X : Q → Bool) : fill X ≠ ∅ := by
    intro e
    have h := toggle X 0
    simp [e] at h
  let f : Unit ⊕ (Q → Bool) → CircularCuts s t := fun r => match r with
    | .inl _ => ⟨∅,valid_empty s t⟩
    | .inr X => ⟨fill X,val X⟩
  have inj' : Function.Injective fill := by
    intro X Y e
    funext c
    have hh (Z : Q → Bool) : rep H c+δ∈fill Z ↔ Z c=true := by
      rw [mem]
      have z := offset_embed H c a
      have zq := qEmbed H c a
      change offset H (rep H c+δ)=a at z
      change qMap H (rep H c+δ)=c at zq
      rw [z,zq]
      change δ = (if Z c then δ else 0) ↔ Z c=true
      cases h : Z c <;> simp [ne]
    have z := hh X
    rw [e,hh Y] at z
    cases hX : X c with
    | false =>
      cases hY : Y c with
      | false => rfl
      | true => have k := z.mp hY; rw [hX] at k; contradiction
    | true =>
      cases hY : Y c with
      | false => have k := z.mpr hX; rw [hY] at k; contradiction
      | true => rfl
  have fi : Function.Injective f := by
    rintro (x|x) (y|y) e
    · cases x; cases y; rfl
    · exact (notempty y (congrArg (fun z : CircularCuts s t => z.val) e).symm).elim
    · exact (notempty x (congrArg (fun z : CircularCuts s t => z.val) e)).elim
    · exact congrArg Sum.inr (inj' (congrArg (fun z : CircularCuts s t => z.val) e))
  have ωH : Nat.card H=2 := by
    let e : H ≃ Bool :=
      { toFun := fun x => decide (x.val=δ)
        invFun := fun b => if b then a else 0
        left_inv := by
          intro x
          apply Subtype.ext
          have E : x.val=0 ∨ x.val=δ := x.prop
          rcases E with E|E <;> simp [E,ne,Ne.symm ne,a]
        right_inv := by intro b; cases b <;> simp [a,ne,Ne.symm ne] }
    rw [Nat.card_congr e]; simp
  have qsize : Nat.card Q=m/2 := by
    have E := H.index_mul_card
    rw [ωH,Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] at E
    change Nat.card Q*2=m at E
    omega
  have n := Nat.card_le_card_of_injective f fi
  rw [Nat.card_sum,Nat.card_fun,qsize] at n
  simpa using n

end ReversalFormal.ShortestCircular
