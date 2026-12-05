import IndependentHoles
namespace TwoExits
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum IndependentHoles
attribute [local instance] Classical.propDecidable

noncomputable def weight (C : Catalog X) (P : Mask X) := (restrict C P).size

theorem strict_size (C : Catalog X) (P Q : Mask X) (sub : ∀ x,P x → Q x)
    (x : X) (qx : Q x) (px : ¬P x) : weight C P<weight C Q := by
  classical
  let A := restrict C P
  let B := restrict C Q
  let q : {x // Q x} := ⟨x,qx⟩
  let f (p : {x // P x}) : {x // Q x} := ⟨p.val,sub _ p.property⟩
  have nd : (A.items.map f).Nodup := List.Pairwise.map _ (fun _ _ h eq => h (Subtype.ext
    (congrArg (fun z : {x // Q x} => z.val) eq))) A.distinct
  have ss : A.items.map f⊆B.items.erase q := by
    intro y h; obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    have ne : f v≠q := by
      intro eq
      have ev : (f v).val=q.val := congrArg Subtype.val eq
      change v.val=x at ev
      exact px (ev ▸ v.property)
    exact (List.mem_erase_of_ne ne).mpr (B.covers _)
  have le := nd.length_le_of_subset ss
  have len := (List.perm_cons_erase (B.covers q)).length_eq
  simp only [List.length_map] at le; simp only [List.length_cons] at len
  change A.items.length<B.items.length; omega

theorem transported_size (C : Catalog X) (B : Bijection X X) (j) (S : Mask X) :
    weight C (transported B j S)=weight C S := by
  let A := restrict C (transported B j S)
  let D := restrict C S
  let f (x : {x // transported B j S x}) : {x // S x} := ⟨iterate B.toFun j x.val,x.property⟩
  let g (x : {x // S x}) : {x // transported B j S x} := ⟨iterate B.fromFun j x.val,by
    change S (iterate B.toFun j (iterate B.fromFun j x.val)); rw [restore]; exact x.property⟩
  have l := size_le A D f (fun {_ _} eq => Subtype.ext (iter_inj B j (congrArg (fun z : {x // S x} => z.val) eq)))
  have r := size_le D A g (fun {_ _} eq => Subtype.ext (iter_inj (flip B) j
    (congrArg (fun z : {x // transported B j S x} => z.val) eq)))
  exact Nat.le_antisymm l r

def pattern (j : Fin 4) (three : Bool) (i : Fin 4) :=
  i=j ∨ i=j+1 ∨ (three=true ∧ i=j+2)
instance (j b i) : Decidable (pattern j b i) := by unfold pattern; infer_instance
theorem shape_id (j k : Fin 4) (b c : Bool)
    (eq : ∀ i,pattern j b i ↔ pattern k c i) : j=k := by decide +revert
theorem has_pair (j : Fin 4) (b : Bool) :
    ∃ i k : Fin 4,i≠k ∧ pattern j b i ∧ pattern j b k := by decide +revert
theorem nested_shape (j : Fin 4) : (∀ i,pattern j false i → pattern j true i) ∧
    (∃ i,pattern j true i ∧ ¬pattern j false i) := by decide +revert

theorem strong (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L)) (big : 10≤C.size)
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (u v : Core L) (ne : u≠v) (ou : tag L (!a) u=none) (ov : tag L (!a) v=none) :
    C.size+5≤missing L C ∨ 2^(C.size-4)≤missing L C := by
  classical
  by_cases co : CoThin (exit L (!a))
  · exact Or.inr (many_middle L C (by omega) (dichotomy L free a B maps co))
  left
  obtain ⟨T,nd,len,ind⟩ := independent_four C B u v ne big
  let pt (i : Fin 4) := T[i.val]'(by have := i.isLt; omega)
  have inj : Function.Injective pt := by
    intro i j e
    have t := congrArg (fun x => T.idxOf x) e
    change T.idxOf (T[i.val]'(by have := i.isLt; omega))=T.idxOf (T[j.val]'(by have := j.isLt; omega)) at t
    rw [nd.idxOf_getElem,nd.idxOf_getElem] at t; exact Fin.ext t
  let S (j : Fin 4) b (x : Core L) := ¬∃ i,pattern j b i ∧ x=pt i
  have sp j b i : ¬S j b (pt i) ↔ pattern j b i := by
    change (¬¬∃ k,pattern j b k ∧ pt i=pt k) ↔ _
    simp only [Classical.not_not]
    exact ⟨fun ⟨k,p,e⟩ => inj e ▸ p,fun p => ⟨i,p,rfl⟩⟩
  have inside j b x (no : ¬S j b x) : x∈T := by
    change ¬¬∃ i,pattern j b i ∧ x=pt i at no
    obtain ⟨i,_,rfl⟩ := Classical.byContradiction (p:=∃ i,pattern j b i ∧ x=pt i) no
    exact List.getElem_mem _
  have notEmpty j b : S j b ≠ (fun _ => False) := by
    obtain ⟨x,no⟩ := pick C T (by omega)
    intro e; exact no (inside j b x (fun yes => Eq.mp (congrFun e x) yes))
  have onlySeed j b (yes : Appears L (S j b)) :
      weight C (S j b)=weight C (exit L (!a)) := by
    obtain ⟨w,_,e⟩ := yes
    rcases forms L free a B maps w with zero|⟨d,eq⟩|⟨d,t,nt,eq⟩
    · exact False.elim (notEmpty j b (e.symm.trans zero))
    · rw [← e,eq]; exact transported_size _ _ _ _
    · have excluded x (out : tag L (!a) x=none) : ¬S j b (iterate B.fromFun d x) := by
        rw [← e,eq]; simp only [transported,restore]; rw [tail_rule L _ _ _ nt,out]; exact id
      exact False.elim (ind d (inside _ _ _ (excluded u ou)) (inside _ _ _ (excluded v ov)))
  have oneMissing j : ∃ b,¬Appears L (S j b) := by
    by_cases h : Appears L (S j false)
    · refine ⟨true,fun h' => ?_⟩
      obtain ⟨i,in3,out2⟩ := (nested_shape j).2
      have sub x (hx : S j true x) : S j false x :=
        fun ⟨k,h,e⟩ => hx ⟨k,(nested_shape j).1 k h,e⟩
      have strict := strict_size C _ _ sub (pt i) (Classical.byContradiction (fun no => out2 ((sp _ _ _).mp no)))
        ((sp _ _ _).mpr in3)
      rw [onlySeed _ _ h,onlySeed _ _ h'] at strict; omega
    · exact ⟨false,h⟩
  let choose j := Classical.choose (oneMissing j)
  let g (j : Fin 4) : {s // ¬Appears L s} := ⟨S j (choose j),Classical.choose_spec (oneMissing j)⟩
  have gi : Function.Injective g := by
    intro j k e; apply shape_id j k (choose j) (choose k); intro i
    have eq := congrFun (congrArg Subtype.val e) (pt i)
    exact ((sp _ _ _).symm.trans (not_congr (Iff.of_eq eq))).trans (sp _ _ _)
  have noCo (T : Mask (Core L)) (small : CoThin T) : ¬Appears L T := by
    rintro ⟨w,_,rfl⟩
    rcases forms L free a B maps w with zero|⟨j,e⟩|⟨j,t,nt,e⟩
    · rw [zero] at small; exact ne (small u v id id)
    · rw [e] at small; exact co (co_back _ _ _ small)
    · rw [e] at small
      have nm x (out : tag L (!a) x=none) : ¬column L ((!a)::t) x := by rw [tail_rule L _ _ _ nt,out]; exact id
      exact ne (co_back _ _ _ small _ _ (nm u ou) (nm v ov))
  let f (i : Unit ⊕ Core L) : {s // ¬Appears L s} := ⟨almostFull i,noCo _ (almost_co i)⟩
  have fi : Function.Injective f := fun {_ _} e => almost_inj (congrArg Subtype.val e)
  have dis i j (eq : f i=g j) : False := by
    have e := congrArg Subtype.val eq
    have t := almost_co i
    change almostFull i=S j (choose j) at e; rw [e] at t
    obtain ⟨x,y,xy,hx,hy⟩ := has_pair j (choose j)
    exact xy (inj (t _ _ ((sp _ _ _).mpr hx) ((sp _ _ _).mpr hy)))
  let I : Bijection (Fin 4) (Fin 4) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have le := two_families (ofFin (addOne C.index)) (ofFin I)
    (restrict (ofFin (masks C)) (fun s => ¬Appears L s)) f g fi gi dis
  rw [fin_size,fin_size] at le; exact le
#print axioms strong
end TwoExits
