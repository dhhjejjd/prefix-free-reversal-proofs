import ReversalFormal.AsymmetricMixedOrbits

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise

/-- Only the short relations needed for the normalization, not an
enumeration of circular masks. -/
def BalancedData {m : Nat} (s t : ZMod m) : Prop :=
  (2 : Nat) • (s+t)=0 ∧ s+t≠0 ∧ s≠t ∧
  s≠0 ∧ t≠0 ∧ (3 : Nat) • s≠0 ∧ (3 : Nat) • t≠0

def Scales {m : Nat} (s t a b : ZMod m) : Prop :=
  ∃ u v : ZMod m, v*u=1 ∧
    ((s=u*a ∧ t=u*b) ∨ (t=u*a ∧ s=u*b))

instance {m : Nat} (s t : ZMod m) : Decidable (BalancedData s t) := by
  unfold BalancedData
  infer_instance

def scales_decision {m : Nat} [Fintype (ZMod m)] (s t a b : ZMod m) :
    Decidable (Scales s t a b) := by
  unfold Scales
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem balanced18_at : ∀ s t : Fin 18,
    BalancedData (s.val : ZMod 18) t.val → Scales (s.val : ZMod 18) t.val 1 8 := by
  letI (a b : ZMod 18) : Decidable (Scales a b 1 8) := scales_decision a b _ _
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem balanced20_at : ∀ s t : Fin 20,
    BalancedData (s.val : ZMod 20) t.val →
      Scales (s.val : ZMod 20) t.val 1 9 ∨ Scales (s.val : ZMod 20) t.val 2 8 := by
  letI (a b : ZMod 20) : Decidable (Scales a b 1 9) := scales_decision a b _ _
  letI (a b : ZMod 20) : Decidable (Scales a b 2 8) := scales_decision a b _ _
  decide

theorem balanced18_types (s t : ZMod 18) (h : BalancedData s t) : Scales s t 1 8 := by
  simpa only [ZMod.natCast_zmod_val] using
    balanced18_at ⟨s.val,ZMod.val_lt s⟩ ⟨t.val,ZMod.val_lt t⟩
      (by simpa only [ZMod.natCast_zmod_val] using h)

theorem balanced20_types (s t : ZMod 20) (h : BalancedData s t) :
    Scales s t 1 9 ∨ Scales s t 2 8 := by
  simpa only [ZMod.natCast_zmod_val] using
    balanced20_at ⟨s.val,ZMod.val_lt s⟩ ⟨t.val,ZMod.val_lt t⟩
      (by simpa only [ZMod.natCast_zmod_val] using h)

theorem balanced_data_of_shortest {m : Nat} (s t : ZMod m) (hne : s≠t)
    (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : w.count false=2) (hv : w.count true=2) : BalancedData s t := by
  have E : w.Perm (grouped 2 2) := by
    apply List.perm_iff_count.2
    intro a
    cases a <;> simp [grouped,hu,hv]
  have H := shortest_perm _ h E
  have W : (s+s)+(t+t)=0 := by simpa [grouped,weight,stepPair,add_assoc] using H.returns
  have Z : (2 : Nat) • (s+t) = 0 := by
    rw [two_nsmul]
    calc
      _ = (s+s)+(t+t) := by ac_rfl
      _ = 0 := W
  have nz (v : List Bool) (hn : v≠[]) (hlen : v.length<4) :
      weight (stepPair s t) v≠0 := by
    intro e
    have X := H.minimal v hn e
    rw [grouped_len] at X
    omega
  refine ⟨Z,?_,hne,?_,?_,?_,?_⟩
  · simpa [weight,stepPair] using nz [false,true] (by decide) (by decide)
  · simpa [weight,stepPair] using nz [false] (by decide) (by decide)
  · simpa [weight,stepPair] using nz [true] (by decide) (by decide)
  · rw [three_nsmul]
    simpa [weight,stepPair,add_assoc]
      using nz [false,false,false] (by decide) (by decide)
  · rw [three_nsmul]
    simpa [weight,stepPair,add_assoc]
      using nz [true,true,true] (by decide) (by decide)

theorem circular_scale_lower {m : Nat} [NeZero m] (s t u v : ZMod m) (h : v*u=1) :
    Nat.card (CircularCuts s t) ≤ Nat.card (CircularCuts (u*s) (u*t)) := by
  classical
  let f : ZMod m ↪ ZMod m := ⟨fun z => u*z,by
    intro a b e
    have r := congrArg (fun x => v*x) e
    simpa [←mul_assoc,h] using r⟩
  have mem (w : ZMod m) (H : Finset (ZMod m)) : f w ∈ H.map f ↔ w∈H := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z,hz,e⟩; exact f.injective e ▸ hz
    · exact fun e => ⟨w,e,rfl⟩
  have valid (H : CircularCuts s t) (x : ZMod m) (hx : x∈H.val.map f) :
      x+u*s ∈ H.val.map f ↔ x+u*t ∉ H.val.map f := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.1 hx
    have es : f z+u*s=f (z+s) := (mul_add _ _ _).symm
    have et : f z+u*t=f (z+t) := (mul_add _ _ _).symm
    rw [es,et,mem,mem]
    exact H.prop z hz
  let φ (H : CircularCuts s t) : CircularCuts (u*s) (u*t) := ⟨H.val.map f,valid H⟩
  have hi : Function.Injective φ :=
    fun a b e => Subtype.ext (Finset.map_injective f (congrArg (fun x => x.val) e))
  letI : Fintype (CircularCuts (u*s) (u*t)) := by unfold CircularCuts; infer_instance
  exact Nat.card_le_card_of_injective φ hi

theorem scale_type_lower {m : Nat} [NeZero m] (s t a b : ZMod m) (h : Scales s t a b) :
    Nat.card (CircularCuts a b) ≤ Nat.card (CircularCuts s t) := by
  obtain ⟨u,v,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact circular_scale_lower a b u v e
  · have H := circular_scale_lower a b u v e
    rwa [Nat.card_congr (circularSwap (u*a) (u*b))] at H

-- These are explicitly constructed sets. The finite checks inspect only
-- their local successors and their translates, not the family of all masks.
def H18 : Finset (ZMod 18) := {0,1,2,10}
def K18 : Finset (ZMod 18) := {0,1,2,10,4,5,6,14}
def H20 : Finset (ZMod 20) := {0,1,2,11}
def K20 : Finset (ZMod 20) := {0,1,2,11,4,5,6,15}
def H20even : Finset (ZMod 20) := {0,2,4,12}
def K20even : Finset (ZMod 20) := {0,2,4,12,1,3,5,13}

def valid_decision {m : Nat} [Fintype (ZMod m)] (s t : ZMod m) (H : Finset (ZMod m)) :
    Decidable (CircularValid s t H) := by unfold CircularValid; infer_instance
def free_decision {m : Nat} [Fintype (ZMod m)] (H : Finset (ZMod m)) :
    Decidable (∀ a : ZMod m, a +ᵥ H = H → a=0) := inferInstance

theorem full_orbit {m : Nat} [NeZero m] (H : Finset (ZMod m))
    (hu : ∀ a : ZMod m, a +ᵥ H=H → a=0) : m ≤ translationCount H := by
  classical
  let φ (a : ZMod m) : AddAction.orbit (ZMod m) H := ⟨a +ᵥ H,⟨a,rfl⟩⟩
  have hi : Function.Injective φ := by
    intro a b e
    have eq : a +ᵥ H=b +ᵥ H := congrArg (fun z => z.val) e
    have r := congrArg (fun U : Finset (ZMod m) => (-b) +ᵥ U) eq
    rw [←add_vadd,←add_vadd,neg_add_cancel,zero_vadd] at r
    have q := hu (-b+a) r
    exact (neg_add_eq_zero.1 q).symm
  letI : Fintype (AddAction.orbit (ZMod m) H) := Fintype.ofFinite _
  have c := Nat.card_le_card_of_injective φ hi
  rw [Nat.card_eq_fintype_card (α:=ZMod m), ZMod.card] at c
  exact c

theorem two_certified_orbits {m : Nat} [NeZero m]
    (s t : ZMod m) (H K : Finset (ZMod m))
    (hH : CircularValid s t H) (hK : CircularValid s t K)
    (pH : H.Nonempty) (pK : K.Nonempty) (hne : H.card≠K.card)
    (freeH : ∀ a : ZMod m, a +ᵥ H=H → a=0)
    (freeK : ∀ a : ZMod m, a +ᵥ K=K → a=0) :
    2*m+1 ≤ Nat.card (CircularCuts s t) := by
  have hd : Disjoint (AddAction.orbit (ZMod m) H) (AddAction.orbit (ZMod m) K) := by
    apply Set.disjoint_left.2
    intro X hX hY
    exact hne ((translated_weight hX).symm.trans (translated_weight hY))
  have e := count_from_two_translation_orbits s t H K hH hK pH pK hd
  have b1 := full_orbit H freeH
  have b2 := full_orbit K freeK
  omega

theorem canonical18 : 37 ≤ Nat.card (CircularCuts (1 : ZMod 18) 8) := by
  letI (H : Finset (ZMod 18)) := valid_decision 1 8 H
  letI (H : Finset (ZMod 18)) := free_decision H
  exact two_certified_orbits 1 8 H18 K18 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem canonical20 : 41 ≤ Nat.card (CircularCuts (1 : ZMod 20) 9) := by
  letI (H : Finset (ZMod 20)) := valid_decision 1 9 H
  letI (H : Finset (ZMod 20)) := free_decision H
  exact two_certified_orbits 1 9 H20 K20 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem canonical20even : 41 ≤ Nat.card (CircularCuts (2 : ZMod 20) 8) := by
  letI (H : Finset (ZMod 20)) := valid_decision 2 8 H
  letI (H : Finset (ZMod 20)) := free_decision H
  exact two_certified_orbits 2 8 H20even K20even (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem no_exceptions_two_mixed {l : Nat} [NeZero l] (hl : 17 ≤ l)
    (s t : ZMod l) (hne : s≠t) (w : List Bool) (h : Shortest (stepPair s t) w)
    (hu : 2 ≤ w.count false) (hv : 2 ≤ w.count true) :
    l+12 ≤ Nat.card (CircularCuts s t) := by
  obtain H|⟨rfl|rfl,uf,vf⟩ := mixed_top_only_two_exceptions hl s t hne w h hu hv
  · exact H
  · have hh := scale_type_lower s t 1 8
      (balanced18_types s t (balanced_data_of_shortest s t hne w h uf vf))
    have B := canonical18.trans hh
    omega
  · have hh := balanced20_types s t (balanced_data_of_shortest s t hne w h uf vf)
    rcases hh with hh|hh
    · have B := canonical20.trans (scale_type_lower s t 1 9 hh)
      omega
    · have B := canonical20even.trans (scale_type_lower s t 2 8 hh)
      omega

end ReversalFormal.ShortestCircular
