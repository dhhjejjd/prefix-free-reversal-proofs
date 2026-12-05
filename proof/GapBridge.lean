import PrefixFreeReversal
namespace GapBridge
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates
attribute [local instance] Classical.propDecidable

noncomputable def splitMap (P : X → Prop) (I : Bijection Y {x // P x}) (O : Bijection Z {x // ¬P x}) :
    Bijection (Y ⊕ Z) X := by
  classical
  let f : Y ⊕ Z → X := fun q => match q with
    | .inl i => (I.toFun i).val
    | .inr i => (O.toFun i).val
  let g (x : X) := if h : P x then Sum.inl (I.fromFun ⟨x,h⟩) else Sum.inr (O.fromFun ⟨x,h⟩)
  refine ⟨f,g,?_,?_⟩
  · intro z; cases z with
    | inl i => simp [f,g,(I.toFun i).property,I.left_inv]
    | inr i => simp [f,g,(O.toFun i).property,O.left_inv]
  · intro x; unfold g; split <;> simp [f,I.right_inv,O.right_inv]

theorem injTo (B : Bijection X Y) : Function.Injective B.toFun :=
  fun {x y} e => (B.left_inv x).symm.trans ((congrArg B.fromFun e).trans (B.left_inv y))

structure Chart (L : Lang Bool) (a : Bool) (B : Bijection (Core L) (Core L)) (h : Core L) (m r : Nat) where
  data : NormalGap.Data m r
  coord : Bijection (NormalGap.Q m r) (Core L)
  origin : coord.toFun (.inl 0)=h
  inner : ∀ i,orbit B.fromFun h (coord.toFun (.inl i))
  rotation : ∀ x,coord.toFun (NormalGap.perm data x)=B.toFun (coord.toFun x)
  copyBit : ∀ x, data.b x=(tag L (!a) (coord.toFun x)).map coord.fromFun

noncomputable def chart (L : Lang Bool) (C : Catalog (Core L)) (a : Bool)
    (B : Bijection (Core L) (Core L)) (h : Core L) (m : Nat) (len : period C B h=m+1)
    (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (separate : ∀ x y z,orbit B.fromFun h x → tag L (!a) x=some z → tag L (!a) y=some z → x=y) :
    Chart L a B h m (restrict C (fun x => ¬orbit B.fromFun h x)).size := by
  classical
  let P := orbit B.fromFun h
  let O := restrict C (fun x => ¬P x)
  let J : Bijection (Fin (m+1)) (Fin (period C B h)) :=
    ⟨fun i => i.cast len.symm,fun i => i.cast len,fun _ => rfl,fun _ => rfl⟩
  let I := chain J (coordinates C B h)
  let K := O.index
  let E := splitMap P I (flip K)
  have ep (i : Fin (m+1)) : E.toFun (.inl i)=(point B h (J.toFun i)).val := rfl
  have out (i : Fin O.size) : E.toFun (.inr i)=(K.fromFun i).val := rfl
  have orig : E.toFun (.inl 0)=h := rfl
  let permO (x : {x // ¬P x}) : {x // ¬P x} := ⟨B.toFun x.val,fun hit => x.property (by
    have q := (orbit_shift C B h (B.toFun x.val) 1).mpr hit
    change P (B.fromFun (B.toFun x.val)) at q; rwa [B.left_inv] at q)⟩
  let invO (x : {x // ¬P x}) : {x // ¬P x} := ⟨B.fromFun x.val,fun hit => x.property
    ((orbit_shift C B h x.val 1).mp hit)⟩
  let W : HoleSupports.Relabel (Fin O.size) :=
    ⟨fun i => K.toFun (permO (K.fromFun i)),fun i => K.toFun (invO (K.fromFun i)),
      fun i => by rw [K.left_inv]; exact (congrArg K.toFun (Subtype.ext (B.left_inv _))).trans (K.right_inv i),
      fun i => by rw [K.left_inv]; exact (congrArg K.toFun (Subtype.ext (B.right_inv _))).trans (K.right_inv i)⟩
  let step (x : NormalGap.Q m O.size) := (tag L (!a) (E.toFun x)).map E.fromFun
  have exit x : step x=none ↔ x=.inl 0 := by
    simp only [step,Option.map_eq_none_iff,sole]
    exact ⟨fun e => injTo E (e.trans orig.symm),fun e => e ▸ orig⟩
  have spec x y (eq : step x=some y) : tag L (!a) (E.toFun x)=some (E.toFun y) := by
    cases v : tag L (!a) (E.toFun x) with
    | none => simp [step,v] at eq
    | some z =>
      simp [step,v] at eq
      rw [← eq,E.right_inv]
  let D : NormalGap.Data m O.size :=
    ⟨W,step,exit,fun x y z hx hy => injTo E ((separate _ _ _ (I.toFun x).property (spec _ _ hx) (spec _ _ hy)).symm)⟩
  refine ⟨D,E,orig,fun i => (I.toFun i).property,?_,fun _ => rfl⟩
  intro q
  cases q with
  | inr i =>
    change (K.fromFun (K.toFun (permO (K.fromFun i)))).val=B.toFun _
    rw [K.left_inv]; rfl
  | inl i =>
    let t := i+NormalGap.neg (1 : NormalGap.L m)
    have plus : t+1=i := by
      simp only [t,NormalGap.assoc,NormalGap.comm (NormalGap.neg (1 : NormalGap.L m)) 1,NormalGap.opposite,Fin.add_zero]
    have e := jump C B h (J.toFun t) 1
    have idx : (⟨(1+(J.toFun t).val)%period C B h,Nat.mod_lt _ (period_spec C B h).1.1⟩ : Fin (period C B h))=J.toFun i := by
      apply Fin.ext; change (1+t.val)%period C B h=i.val
      have k := congrArg Fin.val plus
      change (t.val+1%(m+1))%(m+1)=i.val at k
      rw [Nat.add_mod_mod,Nat.add_comm] at k
      simpa only [len] using k
    rw [idx] at e
    change (point B h (J.toFun t)).val=B.toFun (point B h (J.toFun i)).val
    exact (B.right_inv _).symm.trans (congrArg B.toFun e.symm)

theorem reach (L : Lang Bool) (free : PrefixFree L) (a : Bool)
    (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h : Core L) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (H : Chart L a B h m r) (S : NormalGap.Mask m r) :
    NormalGap.Reach H.data S ↔ ∃ w,w≠[] ∧ (fun x => column L w (H.coord.toFun x))=S := by
  classical
  let col w x := column L w (H.coord.toFun x)
  have blank : col [a]=(fun _ => False) := by
    funext x; exact propext ⟨fun hit => no_empty L free _ ((stays L a _ _ (maps _) []).mp hit),False.elim⟩
  have seed : col [!a]=(fun x => x=.inl 0) := by
    funext x; apply propext
    exact (seed_single L free _ h acc sole _).trans
      ⟨fun eq => injTo H.coord (eq.trans H.origin.symm),fun eq => eq ▸ H.origin⟩
  have spin w : col (a::w)=(fun x => col w (NormalGap.perm H.data x)) := by
    funext x; simp only [col,H.rotation]; exact propext (stays L a _ _ (maps _) _)
  have gate w (nw : w≠[]) : col ((!a)::w)=NormalGap.gate H.data (col w) := by
    funext x; apply propext
    change column L ((!a)::w) _ ↔ _
    rw [tail_rule L _ _ _ nw]; simp only [NormalGap.gate,H.copyBit]
    cases e : tag L (!a) (H.coord.toFun x) with
    | none => simp [val]
    | some z => simp [val,col,H.coord.right_inv]
  constructor
  · intro re
    induction re with
    | blank => exact ⟨[a],by simp,blank⟩
    | seed => exact ⟨[!a],by simp,seed⟩
    | spin _ ih => obtain ⟨w,_,e⟩ := ih; exact ⟨a::w,by simp,(spin w).trans (congrArg (fun T x => T (NormalGap.perm H.data x)) e)⟩
    | letter _ ih => obtain ⟨w,nw,e⟩ := ih; exact ⟨(!a)::w,by simp,(gate w nw).trans (congrArg (NormalGap.gate H.data) e)⟩
  · rintro ⟨w,nw,rfl⟩
    change NormalGap.Reach H.data (col w)
    induction w with
    | nil => contradiction
    | cons b w ih =>
      by_cases ba : b=a
      · subst b
        by_cases empty : w=[]
        · subst w; rw [blank]; exact .blank
        · rw [spin]; exact .spin (ih empty)
      · have other : b=(!a) := by cases a <;> cases b <;> simp_all
        subst b
        by_cases empty : w=[]
        · subst w; rw [seed]; exact .seed
        · rw [gate w empty]; exact .letter (ih empty)

theorem no_extra (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h : Core L) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (big : 3≤period C B h) (budget : missing L C≤C.size)
    (separate : ∀ x y z,orbit B.fromFun h x → tag L (!a) x=some z → tag L (!a) y=some z → x=y) :
    ∀ S,¬Appears L S → ∀ x,orbit B.fromFun h x → S x := by
  classical
  obtain ⟨m,len⟩ : ∃ m,period C B h=m+1 := ⟨period C B h-1,by omega⟩
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let r := O.size
  let H := chart L C a B h m len sole separate
  let E := H.coord
  have equivalent (S : Mask (Core L)) :
      NormalGap.Reach H.data (fun x => S (E.toFun x)) ↔ Appears L S := by
    rw [reach L free a B maps h acc sole H]
    constructor
    · rintro ⟨w,nw,eq⟩
      refine ⟨w,nw,?_⟩; funext x
      have e := congrFun eq (E.fromFun x)
      change column L w (E.toFun (E.fromFun x))=S (E.toFun (E.fromFun x)) at e
      rwa [E.right_inv] at e
    · rintro ⟨w,nw,rfl⟩; exact ⟨w,nw,rfl⟩
  intro S no x xc
  apply Classical.byContradiction; intro hole
  have inside : ∃ i : NormalGap.L m,E.toFun (.inl i)=x := by
    let J : Bijection (Fin (m+1)) (Fin (period C B h)) :=
      ⟨fun i => i.cast len.symm,fun i => i.cast len,fun _ => rfl,fun _ => rfl⟩
    let I := chain J (coordinates C B h)
    exact ⟨I.fromFun ⟨x,xc⟩,congrArg Subtype.val (I.right_inv ⟨x,xc⟩)⟩
  obtain ⟨i,eq⟩ := inside
  have extra : ∃ T,¬NormalGap.Reach H.data T ∧ ¬NormalGap.Full T :=
    ⟨_,fun re => no ((equivalent S).mp re),fun f => hole (eq ▸ f i)⟩
  obtain ⟨f,fi⟩ := NormalGap.gap_injection H.data (by omega) extra
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let translate (T : {s // ¬NormalGap.Reach H.data s}) : {s // ¬Appears L s} :=
    ⟨fun x => T.val (E.fromFun x),by
      intro yes; have re := (equivalent _).mpr yes
      simp only [E.left_inv] at re; exact T.property re⟩
  have ti : Function.Injective translate := by
    intro s t e; apply Subtype.ext; funext x
    have eq := congrFun (congrArg Subtype.val e) (E.toFun x)
    change s.val (E.fromFun (E.toFun x))=t.val (E.fromFun (E.toFun x)) at eq
    rwa [E.left_inv] at eq
  let A : Bijection (Fin r) (Fin r) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let T : Bijection (Fin (m+1)) (Fin (m+1)) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have le := two_families (ofFin (masks (ofFin A))) (ofFin T) M
    (fun s => translate (f (.inl s))) (fun i => translate (f (.inr i)))
    (fun {_ _} e => Sum.inl.inj (fi (ti e))) (fun {_ _} e => Sum.inr.inj (fi (ti e)))
    (fun _ _ e => by have bad := fi (ti e); contradiction)
  rw [fin_size,fin_size,fin_size] at le
  have part := filter_partition C (orbit B.fromFun h)
  rw [cycle_size,len] at part; change m+1+r=C.size at part
  change 2^r+(m+1)≤missing L C at le
  have := exp_gt r; omega

theorem exact_missing (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h : Core L) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (moved : B.fromFun h≠h) (big : 3≤period C B h) (budget : missing L C≤C.size)
    (separate : ∀ x y z,orbit B.fromFun h x → tag L (!a) x=some z → tag L (!a) y=some z → x=y) :
    missing L C=2^(restrict C (fun x => ¬orbit B.fromFun h x)).size := by
  classical
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let f (S : {s // ¬Appears L s}) (x : {x // ¬orbit B.fromFun h x}) := S.val x.val
  have inj : Function.Injective f := by
    intro s t eq; apply Subtype.ext; funext x
    by_cases inside : orbit B.fromFun h x
    · have p := no_extra L free C a B maps h acc sole big budget separate
      exact propext ⟨fun _ => p _ t.property x inside,fun _ => p _ s.property x inside⟩
    · exact congrFun eq ⟨x,inside⟩
  have le := size_le M (ofFin (masks O)) f inj
  rw [fin_size] at le
  exact Nat.le_antisymm le (outside_bound L free C a B maps h ((sole h).mpr rfl) moved)
#print axioms exact_missing
#print axioms chart
#print axioms reach
end GapBridge
