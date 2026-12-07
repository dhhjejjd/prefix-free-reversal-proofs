import ReversalFormal.CosetCounting
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

section Transport
variable {A B : Type*} [Add A] [Add B]

noncomputable def moveCuts (e : A ≃+ B) (s t : A) :
    GroupCuts s t → GroupCuts (e s) (e t) := by
  intro X
  refine ⟨X.val.map e.toEquiv.toEmbedding,?_⟩
  intro x hx
  have H (u : A) : e u ∈ X.val.map e.toEquiv.toEmbedding ↔ u∈X.val := by
    rw [Finset.mem_map]
    exact ⟨fun ⟨y,hy,ey⟩ => e.injective ey ▸ hy,fun hu => ⟨u,hu,rfl⟩⟩
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.1 hx
  change e z + e s ∈ X.val.map e.toEquiv.toEmbedding ↔
    e z + e t ∉ X.val.map e.toEquiv.toEmbedding
  rw [←map_add,←map_add,H,H]
  exact X.prop z hz

noncomputable def cuts_addEquiv (e : A ≃+ B) (s t : A) :
    GroupCuts s t ≃ GroupCuts (e s) (e t) := by
  let f := moveCuts e s t
  let b := moveCuts e.symm (e s) (e t)
  have s' : e.symm (e s)=s := e.symm_apply_apply s
  have t' : e.symm (e t)=t := e.symm_apply_apply t
  let g : GroupCuts (e s) (e t) → GroupCuts s t := by
    intro X
    exact ⟨(b X).val, by simpa only [s',t'] using (b X).prop⟩
  refine ⟨f,g,?_ ,?_⟩
  · intro X
    apply Subtype.ext
    change (X.val.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = X.val
    ext a
    simp only [Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b,⟨u,hu,rfl⟩,rfl⟩
      simpa using hu
    · intro ha
      exact ⟨e a,⟨a,ha,rfl⟩,e.symm_apply_apply a⟩
  · intro X
    apply Subtype.ext
    change (X.val.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = X.val
    ext a
    simp only [Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b,⟨u,hu,rfl⟩,rfl⟩
      simpa using hu
    · intro ha
      exact ⟨e.symm a,⟨a,ha,rfl⟩,e.apply_symm_apply a⟩
end Transport

noncomputable def subgroupCoordinates {m : Nat} (H : AddSubgroup (ZMod m)) :
    H ≃+ ZMod (Nat.card H) :=
  (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic H)).symm

/-- The two elements generate their closure even when regarded
intrinsically as elements of the subgroup. -/
theorem generate_inside {m : Nat} (s t : ZMod m) :
    let H := AddSubgroup.closure ({s,t} : Set (ZMod m))
    let p : H := ⟨s,AddSubgroup.subset_closure (by simp)⟩
    let q : H := ⟨t,AddSubgroup.subset_closure (by simp)⟩
    AddSubgroup.closure ({p,q} : Set H)=⊤ := by
  intro H p q
  apply top_unique
  intro x hx
  have e : (AddSubgroup.closure ({p,q} : Set H)).map H.subtype = H := by
    rw [AddMonoidHom.map_closure]
    change AddSubgroup.closure (H.subtype '' ({p,q} : Set H)) = H
    rw [Set.image_pair]
    rfl
  have hx' : x.val ∈ (AddSubgroup.closure ({p,q} : Set H)).map H.subtype := by rw [e]; exact x.prop
  obtain ⟨y,hy,he⟩ := hx'
  have hxy : y=x := Subtype.ext he
  exact hxy ▸ hy

theorem coordinates_generate {m : Nat} (H : AddSubgroup (ZMod m)) (s t : H)
    (gen : AddSubgroup.closure ({s,t} : Set H)=⊤) :
    AddSubgroup.closure ({subgroupCoordinates H s,subgroupCoordinates H t} : Set (ZMod (Nat.card H)))=⊤ := by
  let e := subgroupCoordinates H
  have h := congrArg (AddSubgroup.map e.toAddMonoidHom) gen
  rw [AddMonoidHom.map_closure,Set.image_pair,
    AddSubgroup.map_top_of_surjective _ e.surjective] at h
  exact h

theorem coordinate_coset_count {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m)) (s t : H) :
    Nat.card (CircularCuts s.val t.val) =
      Nat.card (CircularCuts (subgroupCoordinates H s) (subgroupCoordinates H t)) ^ H.index := by
  have E := Nat.card_congr (cuts_addEquiv (subgroupCoordinates H) s t)
  rw [circular_coset_power H s t, E]
  rfl

end ReversalFormal.ShortestCircular
