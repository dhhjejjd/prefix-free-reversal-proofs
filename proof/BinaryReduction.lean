import FiniteResidual
namespace BinaryReduction
open CanonicalReversal FiniteResidual
abbrev Mask (X : Type) := X → Prop
structure Edge (X : Type) where
  first : X
  other : Option X
  different : some first≠other
def val (s : Mask X) : Option X → Prop
  | none => False
  | some x => s x
def parity (e : Edge X) (s : Mask X) := ¬(s e.first ↔ val s e.other)
def plus (s t : Mask X) : Mask X := fun x => ¬(s x ↔ t x)
theorem plus_val (s t : Mask X) (x : Option X) :
    val (plus s t) x ↔ ¬(val s x ↔ val t x) := by cases x <;> simp [val,plus]
theorem plus_parity (e : Edge X) (s t : Mask X) :
    parity e (plus s t) ↔ ¬(parity e s ↔ parity e t) := by
  classical
  simp only [parity,plus,plus_val]
  grind only
theorem cancel (s t u : Mask X) (h : plus s u=plus t u) : s=t := by
  classical
  funext x; have e := congrFun h x
  simp only [plus] at e
  by_cases a : s x <;> by_cases b : t x <;> by_cases c : u x <;> simp_all

theorem two_edges {a b c d : V} (ab : a≠b) (cd : c≠d) :
    ∃ P : V → Prop, ¬(P a ↔ P b) ∧ ¬(P c ↔ P d) := by
  classical
  by_cases ac : a=c
  · subst c; exact ⟨fun x => x=a,by simp [Ne.symm ab],by simp [Ne.symm cd]⟩
  by_cases ad : a=d
  · subst d; exact ⟨fun x => x=a,by simp [Ne.symm ab],by simp [cd]⟩
  by_cases bc : b=c
  · subst c; exact ⟨fun x => x=b,by simp [ab],by simp [Ne.symm cd]⟩
  by_cases bd : b=d
  · subst d; exact ⟨fun x => x=b,by simp [ab],by simp [cd]⟩
  exact ⟨fun x => x=a ∨ x=c,by simp [Ne.symm ab,bc],by simp [Ne.symm ad,Ne.symm cd]⟩

theorem separate_edges (e g : Edge X) : ∃ s : Mask X, parity e s ∧ parity g s := by
  classical
  obtain ⟨P,h,j⟩ := two_edges e.different g.different
  let s : Mask X := fun x => ¬(P (some x) ↔ P none)
  have norm (x : Option X) : val s x ↔ ¬(P x ↔ P none) := by cases x <;> simp [val,s]
  refine ⟨s,?_,?_⟩ <;> simp only [parity,norm,s] <;> grind only

noncomputable def tag (L : Lang Bool) (a : Bool) (q : Core L) : Option (Core L) := by
  classical
  let x := (residualMachine L).step q.val a
  exact if h : corePred L x then some ⟨x,h⟩ else none
theorem tail_rule (L : Lang Bool) (a : Bool) (q : Core L) (w : List Bool) (hw : w≠[]) :
    column L (a::w) q ↔ val (column L w) (tag L a q) := by
  classical
  let x := (residualMachine L).step q.val a
  have eq : column L (a::w) q=x.val w := rfl
  rw [eq]; unfold tag
  change x.val w ↔ val (column L w) (if h : corePred L x then some (⟨x,h⟩ : Core L) else none)
  split
  · rfl
  · rename_i h
    change x.val w ↔ False
    unfold corePred at h
    by_cases he : x.val=epsilon
    · simp [he,epsilon,hw]
    · have ed : x.val=empty := Classical.byContradiction (fun hd => h ⟨he,hd⟩)
      simp [ed,empty]

def Permutes (L : Lang Bool) (a : Bool) := ∃ B : Bijection (Core L) (Core L),
  ∀ x, tag L a x=some (B.toFun x)
theorem onto_self (C : Catalog X) (f : X → X) (inj : Function.Injective f) : Function.Surjective f := by
  classical
  intro x
  apply Classical.byContradiction
  intro bad
  have nd : (C.items.map f).Nodup := List.Pairwise.map f (fun _ _ h e => h (inj e)) C.distinct
  have sub : C.items.map f ⊆ C.items.erase x := by
    intro y hy
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    exact (List.mem_erase_of_ne (fun eq => bad ⟨q,eq⟩)).mpr (C.covers _)
  have h := nd.length_le_of_subset sub
  have l := (List.perm_cons_erase (C.covers x)).length_eq
  simp at h l; omega

theorem defect (L : Lang Bool) (C : Catalog (Core L)) (a : Bool) (bad : ¬Permutes L a) :
    ∃ e : Edge (Core L), ∀ w, w≠[] → ¬parity e (column L (a::w)) := by
  classical
  by_cases miss : ∃ x, tag L a x=none
  · obtain ⟨x,h⟩ := miss
    refine ⟨⟨x,none,by simp⟩,?_⟩
    intro w hw; have e := tail_rule L a x w hw
    simpa [parity,val,h] using e
  have all (x) : ∃ y, tag L a x=some y := by
    cases eq : tag L a x with
    | none => exact False.elim (miss ⟨x,eq⟩)
    | some y => exact ⟨y,rfl⟩
  let f (x) := Classical.choose (all x)
  have spec x : tag L a x=some (f x) := Classical.choose_spec (all x)
  by_cases inj : Function.Injective f
  · have sur := onto_self C f inj
    let g x := Classical.choose (sur x)
    have fg x : f (g x)=x := Classical.choose_spec (sur x)
    exact False.elim (bad ⟨⟨f,g,fun x => inj (fg _),fg⟩,spec⟩)
  · have col : ∃ x y, f x=f y ∧ x≠y := by
      apply Classical.byContradiction; intro no
      exact inj (fun {x y} h => Classical.byContradiction (fun ne => no ⟨x,y,h,ne⟩))
    obtain ⟨x,y,eq,ne⟩ := col
    refine ⟨⟨x,some y,by simpa using ne⟩,?_⟩
    intro w hw
    have hx := tail_rule L a x w hw
    have hy := tail_rule L a y w hw
    rw [spec,eq] at hx; rw [spec] at hy
    exact fun h => h (hx.trans hy.symm)
theorem undo (s t : Mask X) : plus (plus s t) t=s := by
  classical
  funext x
  simp only [plus]
  apply propext; grind only

theorem double_defect (L : Lang Bool) (C : Catalog (Core L))
    (bad : ∀ a, ¬Permutes L a) : 2^C.size≤4*(missing L C+2) := by
  classical
  obtain ⟨e,de⟩ := defect L C false (bad false)
  obtain ⟨g,dg⟩ := defect L C true (bad true)
  obtain ⟨both,be,bg⟩ := separate_edges e g
  let sig (s : Mask (Core L)) := (decide (parity e s),decide (parity g s))
  let base (v : Bool × Bool) : Mask (Core L) :=
    if h : ∃ s, sig s=v then Classical.choose h else fun _ => False
  have hb (s) : sig (base (sig s))=sig s := by
    unfold base; split
    · rename_i yes; exact Classical.choose_spec yes
    · rename_i no; exact False.elim (no ⟨s,rfl⟩)
  let changeBy v := plus (base v) both
  have violates (s) : parity e (plus s (changeBy (sig s))) ∧ parity g (plus s (changeBy (sig s))) := by
    have h := hb s
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    have p : parity e (base (sig s)) ↔ parity e s := by simpa only [sig,decide_eq_decide] using e1
    have v : parity g (base (sig s)) ↔ parity g s := by simpa only [sig,decide_eq_decide] using e2
    simp [changeBy,plus_parity,p,v,be,bg]
  let U := ofFin (masks C)
  let M := restrict U (fun s => ¬Appears L s)
  let candidates := column L [false] :: column L [true] :: M.items.map Subtype.val
  have covers (s) (h : parity e s ∧ parity g s) : s∈candidates := by
    by_cases ap : Appears L s
    · obtain ⟨w,nw,rfl⟩ := ap
      cases w with
      | nil => contradiction
      | cons a w =>
        cases w with
        | nil => cases a <;> simp [candidates]
        | cons b w =>
          cases a
          · exact False.elim (de _ (by simp) h.1)
          · exact False.elim (dg _ (by simp) h.2)
    · have mem := M.covers ⟨s,ap⟩
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩))
  let zone (v : Bool × Bool) := candidates.map (fun s => plus s (changeBy v))
  have mem (s) : s∈zone (sig s) := List.mem_map.mpr ⟨_,covers _ (violates s),undo _ _⟩
  let zones := zone (false,false) ++ zone (false,true) ++ zone (true,false) ++ zone (true,true)
  have sub : U.items ⊆ zones := by
    intro s _
    have h := mem s
    rcases eq : sig s with ⟨a,b⟩
    rw [eq] at h
    cases a <;> cases b <;> simp only [zones,List.mem_append] <;> simp [h]
  have bound := U.distinct.length_le_of_subset sub
  have full : U.items.length=2^C.size := fin_size (masks C)
  have ms : M.items.length=missing L C := rfl
  simp only [zones,zone,candidates,List.length_append,List.length_map,List.length_cons,full,ms] at bound
  omega

theorem stays (L : Lang Bool) (a) (x y : Core L) (h : tag L a x=some y) (w) :
    column L (a::w) x ↔ column L w y := by
  classical
  simp only [tag] at h
  split at h
  · cases h; rfl
  · contradiction

theorem not_both (L : Lang Bool) (free : PrefixFree L) (q : Core L) :
    ¬(∀ a,Permutes L a) := by
  intro all
  have dead (w : List Bool) (x : Core L) : ¬column L w x := by
    induction w generalizing x with
    | nil => exact fun h => x.property.1 (accepting_residual L free x.val h)
    | cons a w ih =>
      obtain ⟨B,maps⟩ := all a
      exact fun h => ih _ ((stays L a x _ (maps x) w).mp h)
  exact q.property.2 (funext fun w => propext ⟨fun h => dead w q h,False.elim⟩)

theorem unique_permutation (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (q : Core L) (few : 4*(missing L C+2)<2^C.size) :
    ∃ a, Permutes L a ∧ ¬Permutes L (!a) := by
  classical
  have ex : ∃ a,Permutes L a := by
    apply Classical.byContradiction; intro no
    have h := double_defect L C (fun a yes => no ⟨a,yes⟩); omega
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,ha,?_⟩; intro other
  apply not_both L free q
  intro b; cases a <;> cases b <;> first | exact ha | exact other

#print axioms defect
#print axioms double_defect
#print axioms unique_permutation
end BinaryReduction
