import ReversalFormal.ThreeShortPhase

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

theorem pow_agree_on_cycle_of_modEq {A : Type*} (p : Equiv.Perm A) (h : A)
    {i j : ℕ} (e : i≡j [MOD cyclePeriod p h]) (z : PairOrbits.Points p h) :
    (p^i) z.val=(p^j) z.val := by
  let c := PairOrbits.pointCoordinates p h
  have E : (i : ZMod (cyclePeriod p h))=j := (ZMod.natCast_eq_natCast_iff _ _ _).2 e
  have I := PairOrbits.point_integer_shift p h (c z) (i : ℤ)
  have J := PairOrbits.point_integer_shift p h (c z) (j : ℤ)
  rw [Int.cast_natCast] at I
  rw [Int.cast_natCast] at J
  change ((c.symm (c z+(i : ZMod (cyclePeriod p h)))).val)=
    (p^(i:ℤ)) (c.symm (c z)).val at I
  change ((c.symm (c z+(j : ZMod (cyclePeriod p h)))).val)=
    (p^(j:ℤ)) (c.symm (c z)).val at J
  rw [c.symm_apply_apply,zpow_natCast,E] at I
  rw [c.symm_apply_apply,zpow_natCast] at J
  exact I.symm.trans J

theorem pow_agree_at_of_modEq {A : Type*} (p : Equiv.Perm A) (z : A)
    {i j : ℕ} (e : i≡j [MOD cyclePeriod p z]) : (p^i) z=(p^j) z :=
  pow_agree_on_cycle_of_modEq p z e ⟨z,⟨0,by simp⟩⟩

def longShiftMasks (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) : Set (Mask (PairOrbits.Points p h)) :=
  Set.range (fun j : ℕ => fun z : PairOrbits.Points p h => X ((p^j) z.val))

def shortShiftMasks (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) : Set (Mask (Outside p h)) :=
  Set.range (fun j : ℕ => fun z : Outside p h => X ((p^j) z.val))

/-- Independent shifts give an exact Cartesian-product family of distinct
missing masks, disjoint from the full-long-cycle family. -/
theorem missing_short_long_product (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (hc : (cyclePeriod p h).Coprime 3)
    (hs : ∀ z : Outside p h, cyclePeriod p z.val=3)
    (X : Mask (F.CoreState D)) (miss : ¬F.CoreHit D X)
    (hole : ∃ z : PairOrbits.Points p h, X z.val=false) :
    Nat.card (longShiftMasks D F p h X) * Nat.card (shortShiftMasks D F p h X) +
      2^Nat.card (Outside p h) ≤ F.deficit D := by
  classical
  let A := longShiftMasks D F p h X
  let B := shortShiftMasks D F p h X
  let R := Outside p h
  let P := PairOrbits.Points p h
  let combine (UV : A × B) : Mask (F.CoreState D) := fun z =>
    if J : z∈P then UV.1.val ⟨z,J⟩ else UV.2.val ⟨z,J⟩
  have realize (UV : A × B) : ∃ n : ℕ, combine UV=fun z => X ((p^n) z) := by
    obtain ⟨i,I⟩ := UV.1.prop
    obtain ⟨j,J⟩ := UV.2.prop
    let n := Nat.chineseRemainder hc i j
    refine ⟨n.val,?_⟩
    funext z
    by_cases H : z∈P
    · have E := pow_agree_on_cycle_of_modEq p h n.prop.1 ⟨z,H⟩
      unfold combine
      rw [dif_pos H,←I]
      exact congrArg X E.symm
    · have D : n.val≡j [MOD cyclePeriod p z] := by rw [hs ⟨z,H⟩]; exact n.prop.2
      have E := pow_agree_at_of_modEq p z D
      unfold combine
      rw [dif_neg H,←J]
      exact congrArg X E.symm
  let f : A × B → F.Missing D := fun UV => ⟨combine UV,by
    obtain ⟨n,N⟩ := realize UV
    rw [N]
    exact (coreMissing_pow_iff D F a p hp n _).2 miss⟩
  have inject : Function.Injective f := by
    intro uv uv' E
    have S : combine uv=combine uv' := congrArg Subtype.val E
    apply Prod.ext <;> apply Subtype.ext <;> funext z
    · have H := congrFun S z.val
      unfold combine at H
      rwa [dif_pos z.prop,dif_pos z.prop] at H
    · have H := congrFun S z.val
      unfold combine at H
      rwa [dif_neg z.prop,dif_neg z.prop] at H
  let g : Mask R → F.Missing D := fun Y =>
    ⟨fillCycle D F p h Y,all_full_cycle_absent D F a p hp h he hl Y⟩
  have gI : Function.Injective g := fun _ _ E =>
    fillCycle_injective D F p h (congrArg Subtype.val E)
  have d (u : A × B) (v : Mask R) : f u≠g v := by
    intro E
    have S : combine u=fillCycle D F p h v := congrArg Subtype.val E
    obtain ⟨z,Z⟩ := hole
    obtain ⟨n,N⟩ := realize u
    let y := (p^(-(n:ℤ))) z.val
    have yp : y∈P := (PairOrbits.points_shift_iff p h z.val _).2 z.prop
    have cancel : (p^n) y=z.val := inverse_shift p n z.val
    have K := congrFun S y
    rw [N] at K
    change X ((p^n) y)=fillCycle D F p h v y at K
    rw [cancel,Z] at K
    have yP : y∈PairOrbits.Points p h := yp
    rw [fillCycle,dif_pos yP] at K
    contradiction
  letI : Fintype R := Fintype.ofFinite _
  have bound := Nat.card_le_card_of_injective _ (inject.sumElim gI d)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fun] at bound
  simpa [A,B,R,PrefixNormalForm.deficit] using bound


private theorem fin_three_nonconstant_shifts :
    ∀ q : Equiv.Perm (Fin 3), (∀ x, q x≠x) → ∀ B : Fin 3 → Bool,
      (∃ x y, B x≠B y) → ∀ i j : Fin 3,
        (∀ z, B ((q^i.val) z)=B ((q^j.val) z)) → i=j := by decide

theorem nonconstant_short_three (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (hr : Nat.card (Outside p h)=3) (hs : ∀ z : Outside p h, cyclePeriod p z.val=3)
    (X : Mask (F.CoreState D)) (nonc : ∃ x y : Outside p h, X x.val≠X y.val) :
    3≤Nat.card (shortShiftMasks D F p h X) := by
  classical
  let R := Outside p h
  let e : R ≃ Fin 3 := Finite.equivFinOfCardEq hr
  let r := outsidePerm p h
  let q := e.permCongrHom r
  let B (z : Fin 3) := X (e.symm z).val
  have qN (z : Fin 3) : q z≠z := by
    intro E
    let v := e.symm z
    have Z : r v=v := e.injective (E.trans (e.apply_symm_apply z).symm)
    have Z' : p v.val=v.val := by
      have hf := congrArg Subtype.val Z
      have H := outsidePerm_pow_val p h 1 v
      simpa [r] using H.symm.trans (by simpa [r] using hf)
    have d := (fixed_phase_iff_dvd p v.val 1).1 (by simpa using Z')
    rw [hs v] at d
    norm_num at d
  have Bn : ∃ x y, B x≠B y := by
    obtain ⟨x,y,E⟩ := nonc
    exact ⟨e x,e y,by simpa [B] using E⟩
  let f (i : Fin 3) : shortShiftMasks D F p h X :=
    ⟨fun z => X ((p^i.val) z.val),⟨i.val,rfl⟩⟩
  have effect (i : Fin 3) (z : Fin 3) :
      B ((q^i.val) z)=X ((p^i.val) (e.symm z).val) := by
    change B ((e.permCongrHom r ^ i.val) z)=_
    rw [←map_pow]
    change X (e.symm (e ((r^i.val) (e.symm z)))).val=_
    rw [e.symm_apply_apply,outsidePerm_pow_val]
  have fi : Function.Injective f := by
    intro i j E
    apply fin_three_nonconstant_shifts q qN B Bn i j
    intro z
    rw [effect,effect]
    exact congrFun (congrArg Subtype.val E) (e.symm z)
  have K := Nat.card_le_card_of_injective f fi
  simpa using K


/-- A missing mask with full long period cannot have a nonconstant color on
the three outside states in the target deficit band. -/
theorem full_long_missing_short_constant (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hc : (cyclePeriod p h).Coprime 3)
    (hs : ∀ z : Outside p h, cyclePeriod p z.val=3)
    (hr : Nat.card (Outside p h)=3)
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (X : Mask (F.CoreState D)) (miss : ¬F.CoreHit D X)
    (hole : ∃ z : PairOrbits.Points p h, X z.val=false)
    (long : Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X)) :
    ∀ x y : Outside p h, X x.val=X y.val := by
  classical
  intro x y
  by_contra ne
  have B := missing_short_long_product D F a p hp h he (by omega) hc hs X miss hole
  have S := nonconstant_short_three D F p h hr hs X ⟨x,y,ne⟩
  have prod := Nat.mul_le_mul long S
  have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at card
  change Nat.card (PairOrbits.Points p h)+Nat.card (Outside p h)=_ at card
  rw [hr] at card B
  omega

end ReversalFormal.ExitObstructions
