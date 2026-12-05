import CanonicalReversal
import RankedWitness
namespace FiniteResidual
open CanonicalReversal
structure Catalog (X : Type) where
  items : List X
  distinct : items.Nodup
  covers : ∀ x, x∈items

def Catalog.size (C : Catalog X) := C.items.length
noncomputable def Catalog.index (C : Catalog X) : Bijection X (Fin C.size) := by
  classical
  refine ⟨fun x => ⟨C.items.idxOf x,List.idxOf_lt_length_of_mem (C.covers x)⟩,
    fun i => C.items[i.val]'i.isLt,?_,?_⟩
  · intro x; exact List.getElem_idxOf _
  · intro i; apply Fin.ext; exact C.distinct.idxOf_getElem _ i.isLt

def ofFin (B : Bijection X (Fin n)) : Catalog X where
  items := (List.finRange n).map B.fromFun
  distinct := List.Pairwise.map _ (fun x y h e => h (by
    have v := congrArg B.toFun e; simpa [B.right_inv] using v)) (List.nodup_finRange _)
  covers x := List.mem_map.mpr ⟨_,List.mem_finRange _,B.left_inv x⟩

theorem fin_size (B : Bijection X (Fin n)) : (ofFin B).size=n := by simp [Catalog.size,ofFin]

def restrict (C : Catalog X) (p : X → Prop) [DecidablePred p] : Catalog {x // p x} := by
  let xs := C.items.filter (fun x => decide (p x))
  let ys := xs.attachWith p (fun x h => of_decide_eq_true (List.mem_filter.mp h).2)
  refine ⟨ys,?_,?_⟩
  · have nd : (ys.map Subtype.val).Nodup := by
      simp only [ys,List.attachWith_map_subtype_val]; exact C.distinct.filter _
    exact List.Pairwise.of_map Subtype.val (fun _ _ h eq => h (congrArg Subtype.val eq)) nd
  · intro x
    apply (List.mem_attachWith _ x).mpr
    exact List.mem_filter.mpr ⟨C.covers _,decide_eq_true x.property⟩
theorem restrict_size (C : Catalog X) (p : X → Prop) [DecidablePred p] :
    (restrict C p).size=C.items.countP (fun x => decide (p x)) := by
  simp [restrict,Catalog.size,List.countP_eq_length_filter]

theorem size_le (C : Catalog X) (D : Catalog Y) (f : X → Y) (inj : Function.Injective f) :
    C.size≤D.size := by
  have nd : (C.items.map f).Nodup := List.Pairwise.map f (fun x y (h : x≠y) eq => h (inj eq)) C.distinct
  simpa [Catalog.size] using nd.length_le_of_subset (fun _ _ => D.covers _)

def chain (B : Bijection X Y) (D : Bijection Y Z) : Bijection X Z :=
  ⟨fun x => D.toFun (B.toFun x),fun z => B.fromFun (D.fromFun z),
  fun x => by simp [D.left_inv,B.left_inv],fun z => by simp [B.right_inv,D.right_inv]⟩
def flip (B : Bijection X Y) : Bijection Y X := ⟨B.fromFun,B.toFun,B.right_inv,B.left_inv⟩
def addOne (B : Bijection X (Fin n)) : Bijection (Unit ⊕ X) (Fin (n+1)) := by
  let f : Unit ⊕ X → Fin (n+1) := fun s => match s with
    | .inl _ => 0
    | .inr x => (B.toFun x).succ
  let g : Fin (n+1) → Unit ⊕ X := Fin.cases (.inl ()) (fun i => .inr (B.fromFun i))
  refine ⟨f,g,?_,?_⟩
  · intro x; cases x with
    | inl u => cases u; rfl
    | inr x => simp [f,g,B.left_inv]
  · intro i; induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [f,g,B.right_inv]

noncomputable def masks (C : Catalog X) : Bijection (X → Prop) (Fin (2^C.size)) := by
  classical
  let B := C.index
  let enc (s : X → Prop) := fun i => decide (s (B.fromFun i))
  refine ⟨fun s => ⟨RankedWitness.rank _ (enc s),RankedWitness.bound _ _⟩,
    fun i x => RankedWitness.bits _ i.val (B.toFun x)=true,?_,?_⟩
  · intro s; funext x; simp [RankedWitness.bits_rank,enc,B.left_inv]
  · intro i; apply Fin.ext
    have e : enc (fun x => RankedWitness.bits _ i.val (B.toFun x)=true)=RankedWitness.bits _ i.val := by
      funext j; simp [enc,B.right_inv]
    exact (congrArg (RankedWitness.rank _) e).trans (RankedWitness.rank_bits _ _ i.isLt)

def corePred (L : Lang A) (x : State L) := x.val≠epsilon ∧ x.val≠empty
noncomputable def cores (L : Lang A) (D : Catalog (State L)) : Catalog (Core L) := by
  classical exact restrict D (corePred L)

theorem complement_count (xs : List X) (p : X → Prop) [DecidablePred p]
    [DecidablePred (fun x => ¬p x)] :
    xs.countP (fun x => decide (p x)) + xs.countP (fun x => decide (¬p x))=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h] at * <;> omega

theorem core_size (L : Lang Bool) (free : PrefixFree L) (word : ∃ w,L w)
    (D : Catalog (State L)) : (cores L D).size+2=D.size := by
  classical
  obtain ⟨⟨f,hf⟩,⟨d,hd⟩⟩ := terminal_and_sink L free word false
  have fd : f≠d := by
    intro eq
    have h := hf.symm.trans ((congrArg Subtype.val eq).trans hd)
    exact Eq.mp (congrFun h []) rfl
  have cp (x : State L) : corePred L x ↔ x≠f ∧ x≠d := by
    have fe : x.val=epsilon ↔ x=f := ⟨fun e => Subtype.ext (e.trans hf.symm),fun e => e ▸ hf⟩
    have de : x.val=empty ↔ x=d := ⟨fun e => Subtype.ext (e.trans hd.symm),fun e => e ▸ hd⟩
    simp [corePred,fe,de]
  let p := fun x => decide (corePred L x)
  have perm := List.perm_cons_erase (D.covers f)
  have dmem : d∈D.items.erase f := (List.mem_erase_of_ne (Ne.symm fd)).mpr (D.covers d)
  have perm2 := List.perm_cons_erase dmem
  let rest := (D.items.erase f).erase d
  have all (x) (h : x∈rest) : p x=true := by
    apply decide_eq_true; apply (cp x).mpr
    constructor
    · intro eq; subst x; exact D.distinct.not_mem_erase (List.mem_of_mem_erase h)
    · intro eq; subst x; exact (D.distinct.erase _).not_mem_erase h
  have e := (perm.trans (perm2.cons f)).countP_congr (p:=p) (p':=p) (fun _ _ => rfl)
  have len := (perm.trans (perm2.cons f)).length_eq
  have er : rest.countP p=rest.length := by
    rw [List.countP_eq_length_filter]; exact List.length_filter_eq_length_iff.mpr all
  change (restrict D (corePred L)).size+2=D.items.length
  rw [restrict_size]
  change D.items.countP p+2=_
  have pf : p f=false := by simp [p,cp]
  have pd : p d=false := by simp [p,cp]
  simp only [List.countP_cons,pf,pd,Bool.false_eq_true,if_false,Nat.add_zero] at e
  change D.items.countP p=rest.countP p at e
  simp only [List.length_cons] at len
  rw [e,er]; exact len.symm

def Appears (L : Lang A) (s : Core L → Prop) := ∃ w, w≠[] ∧ column L w=s
noncomputable def missing (L : Lang A) (C : Catalog (Core L)) : Nat := by
  classical exact (restrict (ofFin (masks C)) (fun s => ¬Appears L s)).size

noncomputable def exact_count (L : Lang Bool) (free : PrefixFree L) (word : ∃ w,L w)
    (D : Catalog (State L)) :
    Bijection (State (rev L)) (Fin (1+2^(D.size-2)-missing L (cores L D))) := by
  classical
  let C := cores L D
  let U := ofFin (masks C)
  let T := restrict U (Appears L)
  have total := complement_count U.items (Appears L)
  have full := fin_size (masks C)
  have hcore := core_size L free word D
  have part : T.size+missing L C=U.size := by
    unfold T missing; rw [restrict_size,restrict_size]; exact total
  have ec : C.size=D.size-2 := by change C.size+2=D.size at hcore; omega
  change U.size=2^C.size at full
  have eq : T.size+1=1+2^(D.size-2)-missing L C := by rw [← ec]; omega
  exact eq ▸ chain (decomposition L free word) (addOne T.index)

#print axioms core_size
#print axioms exact_count
end FiniteResidual
