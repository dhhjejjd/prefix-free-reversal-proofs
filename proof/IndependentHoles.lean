import Exceptional
namespace IndependentHoles
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum
attribute [local instance] Classical.propDecidable
def independent (B : Bijection X X) (u v : X) (T : List X) :=
  ∀ j, iterate B.fromFun j u∈T → iterate B.fromFun j v∉T

theorem pick (C : Catalog X) (xs : List X) (small : xs.length<C.size) : ∃ x,x∉xs := by
  apply Classical.byContradiction; intro no
  have sub : C.items⊆xs := fun x _ => Classical.byContradiction (fun n => no ⟨x,n⟩)
  have le := C.distinct.length_le_of_subset sub
  change C.size≤_ at le; omega

theorem pick_list (C : Catalog X) (n : Nat) (bound : n≤C.size) :
    ∃ T : List X,T.Nodup ∧ T.length=n := by
  induction n with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨T,nd,len⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := pick C T (by omega)
    exact ⟨x::T,List.nodup_cons.mpr ⟨hx,nd⟩,by simp [len]⟩

theorem independent_four (C : Catalog X) (B : Bijection X X) (u v : X) (ne : u≠v)
    (big : 10≤C.size) : ∃ T,T.Nodup ∧ T.length=4 ∧ independent B u v T := by
  classical
  by_cases same : orbit B.fromFun u v
  · obtain ⟨s,vs⟩ := same
    let p := iterate B.fromFun s
    let q := iterate B.toFun s
    have fixedfree (x) (orb : orbit B.fromFun u x) : p x≠x := by
      obtain ⟨j,rfl⟩ := orb
      intro eq
      change iterate B.fromFun s (iterate B.fromFun j u)=iterate B.fromFun j u at eq
      rw [←iterate_add,Nat.add_comm,iterate_add,vs] at eq
      exact ne (iter_inj (flip B) j eq).symm
    have build (n : Nat) (b : n≤4) : ∃ T,T.Nodup ∧ T.length=n ∧ independent B u v T := by
      induction n with
      | zero => exact ⟨[],by simp,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
      | succ n ih =>
        obtain ⟨T,nd,len,avoid⟩ := ih (by omega)
        let ban := T++T.map p++T.map q
        have sb : ban.length<C.size := by simp [ban,len]; omega
        obtain ⟨x,fresh⟩ := pick C ban sb
        have a : x∉T ∧ x∉T.map p ∧ x∉T.map q := by simpa [ban] using fresh
        refine ⟨x::T,List.nodup_cons.mpr ⟨a.1,nd⟩,by simp [len],?_⟩
        intro j hu hv
        let y := iterate B.fromFun j u
        have py : p y=iterate B.fromFun j v := by
          change iterate B.fromFun s (iterate B.fromFun j u)=_
          rw [←iterate_add,Nat.add_comm,iterate_add,vs]
        change y∈x::T at hu
        rw [←py] at hv
        rcases List.mem_cons.mp hu with yx|ym <;> rcases List.mem_cons.mp hv with px|pm
        · exact fixedfree y ⟨j,rfl⟩ (px.trans yx.symm)
        · exact a.2.2 (List.mem_map.mpr ⟨_,pm,(restore B s y).trans yx⟩)
        · exact a.2.1 (List.mem_map.mpr ⟨_,ym,px⟩)
        · exact avoid j ym (py ▸ pm)
    exact build 4 (by decide)
  · let I := restrict C (orbit B.fromFun u)
    let O := restrict C (fun x => ¬orbit B.fromFun u x)
    have sum : I.size+O.size=C.size := filter_partition C _
    by_cases bi : 4≤I.size
    · obtain ⟨T,nd,len⟩ := pick_list I 4 bi
      refine ⟨T.map Subtype.val,List.Pairwise.map _ (fun _ _ h eq => h (Subtype.ext eq)) nd,by simp [len],?_⟩
      intro j _ hv
      obtain ⟨y,_,hy⟩ := List.mem_map.mp hv
      exact same ((orbit_shift C B u v j).mp (hy ▸ y.property))
    · obtain ⟨T,nd,len⟩ := pick_list O 4 (by omega)
      refine ⟨T.map Subtype.val,List.Pairwise.map _ (fun _ _ h eq => h (Subtype.ext eq)) nd,by simp [len],?_⟩
      intro j hu
      obtain ⟨y,_,hy⟩ := List.mem_map.mp hu
      exact False.elim (y.property (hy.symm ▸ (show orbit B.fromFun u (iterate B.fromFun j u) from ⟨j,rfl⟩)))
#print axioms independent_four
end IndependentHoles
