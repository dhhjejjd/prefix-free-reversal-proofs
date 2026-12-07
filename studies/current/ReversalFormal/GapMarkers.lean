import ReversalFormal.GapPatterns

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise

noncomputable def signature {m : Nat} (offsets : List Nat) (H : Finset (ZMod m)) :
    Finset (ZMod m) := by
  classical exact H.filter (fun z => ∀ d∈offsets, z+(d : ZMod m)∈H)

theorem signature_translate {m : Nat} (offsets : List Nat) (a : ZMod m)
    (H : Finset (ZMod m)) :
    signature offsets (a +ᵥ H) = a +ᵥ signature offsets H := by
  classical
  ext z
  have e : a+(z-a)=z := by rw [add_comm]; exact sub_add_cancel z a
  have mem (T : Finset (ZMod m)) (u : ZMod m) : a+u ∈ a +ᵥ T ↔ u∈T :=
    Finset.add_mem_vadd_finset_iff a
  set u := z-a
  rw [←e,mem]
  simp only [signature,Finset.mem_filter,add_assoc,mem]

theorem signature_single {m : Nat} [NeZero m] (ds : List Nat)
    (P : Nat → Prop) [DecidablePred P] (r : Nat) (hr : r<m)
    (le : ∀ d∈ds, d≤m)
    (H : ∀ x<m, (P x ∧ ∀ d∈ds, P (wrap m x d)) ↔ x=r) :
    signature ds (pattern P) = {((r : Nat) : ZMod m)} := by
  ext z
  simp only [signature,Finset.mem_filter,mem_pattern,Finset.mem_singleton]
  have J : (∀ d∈ds, P (z+(d : ZMod m)).val) ↔ ∀ d∈ds, P (wrap m z.val d) := by
    constructor <;> intro G d hd
    · rw [←val_add_step z d (le d hd)]
      exact G d hd
    · rw [val_add_step z d (le d hd)]
      exact G d hd
  rw [J,H z.val (ZMod.val_lt z)]
  constructor
  · intro e
    rw [←ZMod.natCast_zmod_val z,e]
  · intro e
    rw [e,ZMod.val_natCast_of_lt hr]

theorem signature_at {m : Nat} [NeZero m] (ds : List Nat) (P : Nat → Prop)
    [DecidablePred P] (x : Nat) (hx : x<m) (hP : P x)
    (hD : ∀ d∈ds, x+d<m ∧ P (x+d)) :
    (x : ZMod m) ∈ signature ds (pattern P) := by
  simp only [signature,Finset.mem_filter,mem_pattern]
  refine ⟨by rwa [ZMod.val_natCast_of_lt hx],?_⟩
  intro d hd
  obtain ⟨hh,h⟩ := hD d hd
  rwa [←Nat.cast_add,ZMod.val_natCast_of_lt hh]

theorem free_of_signature {m : Nat} [NeZero m] (ds : List Nat)
    (H : Finset (ZMod m)) (z : ZMod m) (hs : signature ds H={z}) :
    ∀ a : ZMod m, a +ᵥ H=H → a=0 := by
  intro a e
  have J : a+z ∈ a +ᵥ signature ds H :=
    (Finset.add_mem_vadd_finset_iff a).2 (by rw [hs]; simp)
  rw [←signature_translate,e,hs,Finset.mem_singleton] at J
  exact add_right_cancel (J.trans (zero_add z).symm)

theorem gap_two_orbit_count {m : Nat} [NeZero m] (s t : ZMod m)
    (H K : Finset (ZMod m)) (hH : CircularValid s t H) (hK : CircularValid s t K)
    (ds es : List Nat) (u v x y : ZMod m) (hxy : x≠y)
    (h1 : signature ds H={u}) (h2 : signature es K={v})
    (hx : x∈signature ds K) (hy : y∈signature ds K) :
    2*m+1 ≤ Nat.card (CircularCuts s t) := by
  classical
  have wH : u ∈ signature ds H := by rw [h1]; simp
  have pH : H.Nonempty := ⟨u,(Finset.mem_filter.1 wH).1⟩
  have pK : K.Nonempty := ⟨x,(Finset.mem_filter.1 hx).1⟩
  have D : Disjoint (AddAction.orbit (ZMod m) H) (AddAction.orbit (ZMod m) K) := by
    apply Set.disjoint_left.2
    intro Z hZ kZ
    obtain ⟨a,ea⟩ := AddAction.mem_orbit_iff.1 hZ
    obtain ⟨b,eb⟩ := AddAction.mem_orbit_iff.1 kZ
    change a +ᵥ H=Z at ea
    change b +ᵥ K=Z at eb
    have E : (signature ds H).card = (signature ds K).card := by
      calc
        _ = (signature ds (a +ᵥ H)).card := by rw [signature_translate,Finset.card_vadd_finset]
        _ = (signature ds (b +ᵥ K)).card := by rw [ea,eb]
        _ = _ := by rw [signature_translate,Finset.card_vadd_finset]
    have sub : ({x,y} : Finset (ZMod m))⊆signature ds K := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hx hy
    have C := Finset.card_le_card sub
    rw [Finset.card_pair hxy] at C
    rw [h1,Finset.card_singleton] at E
    omega
  have N := count_from_two_translation_orbits s t H K hH hK pH pK D
  have nH := full_orbit H (free_of_signature ds H u h1)
  have nK := full_orbit K (free_of_signature es K v h2)
  omega

end ReversalFormal.ShortestCircular
