import BinaryReduction
namespace ExitOrbit
open CanonicalReversal FiniteResidual BinaryReduction
def iterate (f : X → X) : Nat → X → X
  | 0 => id
  | n+1 => fun x => iterate f n (f x)
def orbit (f : X → X) (h x : X) := ∃ n, iterate f n h=x
def transported (B : Bijection X X) (n : Nat) (S : Mask X) : Mask X := fun x => S (iterate B.toFun n x)
theorem restore (B : Bijection X X) (n) (x : X) :
    iterate B.toFun n (iterate B.fromFun n x)=x := by
  have commute (f : X → X) (j : Nat) (x : X) : iterate f j (f x)=f (iterate f j x) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => exact ih (f x)
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change iterate B.toFun n (B.toFun (iterate B.fromFun n (B.fromFun x)))=x
    rw [commute B.fromFun n, B.right_inv,ih]

def exit (L : Lang Bool) (a : Bool) (q : Core L) := column L [a] q
theorem seed_exits (L : Lang Bool) (free : PrefixFree L) (a q) (hit : exit L a q) :
    tag L a q=none := by
  classical
  let x := (residualMachine L).step q.val a
  have he := accepting_residual L free x (show x.val [] from hit)
  have no : ¬corePred L x := fun h => h.1 he
  change (if h : corePred L x then some (⟨x,h⟩ : Core L) else none)=none
  simp [no]
theorem no_empty (L : Lang Bool) (free : PrefixFree L) (q : Core L) :
    ¬column L [] q := fun h => q.property.1 (accepting_residual L free q.val h)

theorem has_exit (L : Lang Bool) (free : PrefixFree L) (q : Core L)
    (a) (perm : Permutes L a) : ∃ h,exit L (!a) h := by
  classical
  obtain ⟨B,maps⟩ := perm
  apply Classical.byContradiction; intro none
  have dead (w : List Bool) (x : Core L) : ¬column L w x := by
    induction w generalizing x with
    | nil => exact no_empty L free x
    | cons c w ih =>
      by_cases e : c=a
      · subst c; exact fun h => ih _ ((stays L a x _ (maps x) w).mp h)
      have eq : c=(!a) := by cases c <;> cases a <;> simp_all
      subst c
      cases w with
      | nil => exact fun h => none ⟨x,h⟩
      | cons d w =>
        rw [tail_rule L _ _ _ (by simp)]
        cases tag L (!a) x with
        | none => exact id
        | some y => exact ih y
  exact q.property.2 (funext fun w => propext ⟨fun h => dead w q h,False.elim⟩)

theorem forms (L : Lang Bool) (free : PrefixFree L) (a : Bool) (B : Bijection (Core L) (Core L))
    (maps : ∀ x,tag L a x=some (B.toFun x)) (w : List Bool) :
    column L w=(fun _ => False) ∨
    (∃ j,column L w=transported B j (exit L (!a))) ∨
    (∃ j v,v≠[] ∧ column L w=transported B j (column L ((!a)::v))) := by
  induction w with
  | nil => exact Or.inl (funext fun x => propext ⟨no_empty L free x,False.elim⟩)
  | cons c w ih =>
    by_cases same : c=a
    · subst c
      have eq : column L (a::w)=transported B 1 (column L w) :=
        funext fun x => propext (stays _ _ _ _ (maps x) w)
      rw [eq]
      rcases ih with h|⟨j,h⟩|⟨j,v,ne,h⟩
      · left; rw [h]; rfl
      · exact Or.inr (Or.inl ⟨j+1,congrArg (transported B 1) h⟩)
      · exact Or.inr (Or.inr ⟨j+1,v,ne,congrArg (transported B 1) h⟩)
    · have eq : c=(!a) := by cases a <;> cases c <;> simp_all
      subst c
      cases w with
      | nil => exact Or.inr (Or.inl ⟨0,rfl⟩)
      | cons b w => exact Or.inr (Or.inr ⟨0,_,by simp,rfl⟩)

theorem full_orbit (L : Lang Bool) (free : PrefixFree L) (a) (B : Bijection (Core L) (Core L))
    (maps : ∀ x,tag L a x=some (B.toFun x)) (h : Core L) (out : tag L (!a) h=none)
    (S : Mask (Core L)) (full : ∀ x,orbit B.fromFun h x → S x) (reach : Appears L S) :
    ∃ j,S=transported B j (exit L (!a)) := by
  obtain ⟨w,_,rfl⟩ := reach
  rcases forms L free a B maps w with e|seed|⟨j,v,ne,e⟩
  · exact False.elim (Eq.mp (congrFun e h) (full h ⟨0,rfl⟩))
  · exact seed
  · let x := iterate B.fromFun j h
    have hy := Eq.mp (congrFun e x) (full x ⟨j,rfl⟩)
    change column L ((!a)::v) (iterate B.toFun j (iterate B.fromFun j h)) at hy
    rw [restore,tail_rule L _ _ _ ne,out] at hy
    exact False.elim hy

theorem obstruction (L : Lang Bool) (free : PrefixFree L) (a) (B : Bijection (Core L) (Core L))
    (maps : ∀ x,tag L a x=some (B.toFun x)) (h : Core L) (out : tag L (!a) h=none)
    (S : Mask (Core L)) (full : ∀ x,orbit B.fromFun h x → S x)
    (avoid : ∀ j,S≠transported B j (exit L (!a))) : ¬Appears L S := by
  intro yes
  obtain ⟨j,eq⟩ := full_orbit L free a B maps h out S full yes
  exact avoid j eq

theorem iterate_add (f : X → X) (n t : Nat) (x : X) :
    iterate f (n+t) x=iterate f n (iterate f t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (f x)

theorem periodic (C : Catalog X) (B : Bijection X X) (x : X) :
    ∃ n,0<n ∧ iterate B.fromFun n x=x := by
  classical
  let F : Fin (C.size+1) → X := fun i => iterate B.fromFun i.val x
  have dup : ∃ i j, F i=F j ∧ i≠j := by
    apply Classical.byContradiction; intro no
    have inj : Function.Injective F := fun {i j} eq =>
      Classical.byContradiction (fun ne => no ⟨i,j,eq,ne⟩)
    let I : Bijection (Fin (C.size+1)) (Fin (C.size+1)) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have le := size_le (ofFin I) C F inj
    rw [fin_size] at le; omega
  obtain ⟨i,j,eq,ne⟩ := dup
  have diff (u v : Fin (C.size+1)) (lt : u.val<v.val) (e : F u=F v) :
      ∃ n,0<n ∧ iterate B.fromFun n x=x := by
    refine ⟨v.val-u.val,by omega,?_⟩
    change iterate B.fromFun u.val x=iterate B.fromFun v.val x at e
    have ee : iterate B.fromFun v.val x=iterate B.fromFun u.val (iterate B.fromFun (v.val-u.val) x) := by
      rw [← iterate_add]; congr 1; omega
    rw [ee] at e
    have z := congrArg (iterate B.toFun u.val) e
    simpa only [restore] using z.symm
  by_cases lt : i.val<j.val
  · exact diff i j lt eq
  · exact diff j i (by have h : i.val≠j.val := fun e => ne (Fin.ext e); omega) eq.symm

theorem forward_closed (C : Catalog X) (B : Bijection X X) (x y : X)
    (h : orbit B.fromFun x y) : orbit B.fromFun x (B.toFun y) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨n,pos,per⟩ := periodic C B x
  have e : iterate B.fromFun (t+n) x=iterate B.fromFun t x := by rw [iterate_add,per]
  obtain ⟨u,hu⟩ : ∃ u,t+n=u+1 := ⟨t+n-1,by omega⟩
  have step : iterate B.fromFun (1+u) x=B.fromFun (iterate B.fromFun u x) := iterate_add _ 1 u x
  rw [hu,Nat.add_comm,step] at e
  exact ⟨u,(B.right_inv _).symm.trans (congrArg B.toFun e)⟩

theorem seed_cannot_fill (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x, tag L a x=some (B.toFun x))
    (h : Core L) (all : ∀ x,orbit B.fromFun h x → exit L (!a) x) :
    ∀ x,orbit B.fromFun h x → x=h := by
  have uniform (w : List Bool) (x y : Core L) (hx : orbit B.fromFun h x)
      (hy : orbit B.fromFun h y) : column L w x ↔ column L w y := by
    induction w generalizing x y with
    | nil => simp [no_empty L free]
    | cons c w ih =>
      by_cases eq : c=a
      · subst c; rw [stays L a x _ (maps x),stays L a y _ (maps y)]
        exact ih _ _ (forward_closed C B _ _ hx) (forward_closed C B _ _ hy)
      have other : c=(!a) := by cases c <;> cases a <;> simp_all
      subst c
      cases w with
      | nil => exact ⟨fun _ => all y hy,fun _ => all x hx⟩
      | cons d w =>
        rw [tail_rule L _ x _ (by simp),tail_rule L _ y _ (by simp),
          seed_exits L free _ x (all x hx),seed_exits L free _ y (all y hy)]
  intro x hx
  exact Subtype.ext (Subtype.ext (funext fun w => propext (uniform w x h hx ⟨0,rfl⟩)))

theorem missing_full_cycle (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h : Core L) (out : tag L (!a) h=none)
    (moved : B.fromFun h≠h) (S : Mask (Core L)) (full : ∀ x,orbit B.fromFun h x → S x) :
    ¬Appears L S := by
  intro yes
  obtain ⟨j,eq⟩ := full_orbit L free a B maps h out S full yes
  have all (x) (hx : orbit B.fromFun h x) : exit L (!a) x := by
    obtain ⟨t,rfl⟩ := hx
    have mem := full _ (show orbit B.fromFun h (iterate B.fromFun j (iterate B.fromFun t h)) from
      ⟨j+t,iterate_add _ _ _ _⟩)
    rw [eq] at mem
    simpa only [transported,restore] using mem
  exact moved (seed_cannot_fill L free C a B maps h all _ ⟨1,rfl⟩)

attribute [local instance] Classical.propDecidable

theorem outside_bound (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h : Core L) (out : tag L (!a) h=none) (moved : B.fromFun h≠h) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x) ).size
      ≤ missing L C := by
  classical
  let O := restrict C (fun x => ¬orbit B.fromFun h x)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let fill (u : Mask {x // ¬orbit B.fromFun h x}) (x : Core L) : Prop :=
    if e : orbit B.fromFun h x then True else u ⟨x,e⟩
  have whole u x (hx : orbit B.fromFun h x) : fill u x := by simp [fill,hx]
  let f (u) : {s // ¬Appears L s} := ⟨fill u,missing_full_cycle L free C a B maps h out moved _ (whole u)⟩
  have inj : Function.Injective f := by
    intro u v e
    funext x
    have eq := congrFun (congrArg Subtype.val e) x.val
    change fill u x.val=fill v x.val at eq
    simpa only [fill,dif_neg x.property] using eq
  have le := size_le (ofFin (masks O)) M f inj
  rw [fin_size] at le; exact le
#print axioms missing_full_cycle
#print axioms outside_bound
#print axioms forms
#print axioms has_exit
#print axioms full_orbit
end ExitOrbit
