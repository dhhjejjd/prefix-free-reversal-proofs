import Maximum
namespace AnalyticUpper
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum
attribute [local instance] Classical.propDecidable
def Good (s t : Fin n) (D : Fin n → Prop) := ∀ i,D i → (D (i+s) ↔ ¬D (i+t))
theorem rotate_good (s t j : Fin n) (D : Fin n → Prop) (ok : Good s t D) :
    Good s t (fun i => D (i+j)) := by
  have swap (i x : Fin n) : (i+x)+j=(i+j)+x := by
    apply Fin.ext; simp only [Fin.val_add,Nat.mod_add_mod]
    rw [Nat.add_assoc,Nat.add_comm x.val j.val,←Nat.add_assoc]
  intro i h; simpa only [swap i s,swap i t] using ok (i+j) h

theorem distinct_shift (n : Nat) (pos : 0<n) (D : Fin n → Prop) (yes : ∃ i,D i) (no : ∃ i,¬D i) :
    ∃ j : Fin n,D≠(fun i => D (i+j)) := by
  obtain ⟨i,hi⟩ := yes
  obtain ⟨v,hv⟩ := no
  let j : Fin n := ⟨(v.val+(n-i.val))%n,Nat.mod_lt _ pos⟩
  have eq : i+j=v := by
    apply Fin.ext
    change (i.val+(v.val+(n-i.val))%n)%n=v.val
    rw [Nat.add_mod_mod,show i.val+(v.val+(n-i.val))=v.val+n by have := i.isLt; omega]
    simp [Nat.mod_eq_of_lt v.isLt]
  refine ⟨j,fun e => hv (?_)⟩
  have := Eq.mp (congrFun e i) hi; rwa [eq] at this

theorem lift_good (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (s t : Fin (period C B h)) (z) (cu : tag L (!a) (point B h s).val=some z)
    (cv : tag L (!a) (point B h t).val=some z) (four : 4≤period C B h) :
    ∃ f : {P // Good s t P} → {S // ¬Appears L S}, Function.Injective f := by
  classical
  let l := period C B h
  let E := coordinates C B h
  let zero : Fin l := ⟨0,(period_spec C B h).1.1⟩
  let I : Bijection (Fin l) (Fin l) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  let keep (P : Fin l → Prop) (x : Core L) : Prop :=
    if hx : orbit B.fromFun h x then ¬P (E.fromFun ⟨x,hx⟩) else False
  have kp P (i : Fin l) : keep P (point B h i).val ↔ ¬P i := by
    have eq : E.fromFun (point B h i)=i := E.left_inv i
    simp only [keep,dif_pos (point B h i).property,eq]
  let ji (b : Nat) : Fin l := ⟨b%l,Nat.mod_lt _ (period_spec C B h).1.1⟩
  have atTime P b (i : Fin l) :
      keep P (iterate B.fromFun b (point B h i).val) ↔ ¬P (ji b+i) := by
    rw [← jump C B h i b,kp]
    have e : (⟨(b+i.val)%l,Nat.mod_lt _ (period_spec C B h).1.1⟩ : Fin l)=ji b+i := by apply Fin.ext; simp [ji,Fin.val_add,Nat.mod_add_mod]
    rw [e]
  have noSet P (good : Good s t P) : ¬Appears L (keep P) := by
    apply CollisionOrbit.obstruction L free a B maps h acc sole _ _ z cu cv
    · intro thin
      apply at_least_two (ofFin I) (by rw [fin_size]; exact four) (fun i => ¬P i)
        (fun i => i+s) (fun i => i+t) (add_inj _) (add_inj _)
      · intro i hh; have hpi : P i := Classical.byContradiction hh
        by_cases hs : P (i+s)
        · exact Or.inr ((good i hpi).mp hs)
        · exact Or.inl hs
      · intro x y hx hy
        exact point_inj C B h (Subtype.ext (thin _ _ ((kp _ _).mpr hx) ((kp _ _).mpr hy)))
    · intro b hole
      have ze : ji b+zero=ji b := by apply Fin.ext; simp [zero,Fin.val_add,Nat.mod_eq_of_lt (ji b).isLt]
      have hit : P (ji b) := by
        apply Classical.byContradiction; intro nn; apply hole
        exact (atTime _ b zero).mpr (ze.symm ▸ nn)
      rw [atTime,atTime]
      have v := good (ji b) hit
      exact fun same => by
        by_cases hs : P (ji b+s)
        · exact (same.mpr (v.mp hs)) hs
        · exact hs (v.mpr (same.mp hs))
  let M := restrict (ofFin (masks C)) (fun S => ¬Appears L S)
  let f (P : Fin l → Prop) (ok : Good s t P) : {S // ¬Appears L S} := ⟨keep P,noSet _ ok⟩
  have inject (P Q) (p q) (e : f P p=f Q q) : P=Q := by
    funext i
    have ee := congrFun (congrArg Subtype.val e) (point B h i).val
    have n := ((kp _ i).symm.trans (Iff.of_eq ee)).trans (kp _ i)
    by_cases p : P i <;> by_cases q : Q i <;> simp_all
  exact ⟨fun P => f P.val P.property,fun {x y} e => Subtype.ext (inject x.val y.val x.property y.property e)⟩

theorem inner_three (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v)
    (four : 4≤period C B h) : 3≤missing L C := by
  classical
  let l := period C B h
  let E := coordinates C B h
  let s := E.fromFun ⟨u,iu⟩
  let t := E.fromFun ⟨v,iv⟩
  let zero : Fin l := ⟨0,(period_spec C B h).1.1⟩
  let I : Bijection (Fin l) (Fin l) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have su : (point B h s).val=u := congrArg Subtype.val (E.right_inv ⟨u,iu⟩)
  have tv : (point B h t).val=v := congrArg Subtype.val (E.right_inv ⟨v,iv⟩)
  have nz (q : Fin l) (eq : tag L (!a) (point B h q).val=some z) : q≠zero := by
    intro e; subst q; change tag L (!a) h=some z at eq
    rw [(sole h).mpr rfl] at eq; contradiction
  have cs := nz s (su ▸ cu)
  have ct := nz t (tv ▸ cv)
  have st : s≠t := fun e => ne (su.symm.trans ((congrArg (fun x => (point B h x).val) e).trans tv))
  have comm (i j : Fin l) : i+j=j+i := by apply Fin.ext; simp [Fin.val_add,Nat.add_comm]
  have fixed (q i : Fin l) (neq : q≠zero) : i+q≠i := by
    intro e; apply neq; apply add_inj i
    change q+i=zero+i
    rw [comm q i]; rw [e]; apply Fin.ext; simp [Fin.val_add,zero,Nat.mod_eq_of_lt i.isLt]
  have apart (i : Fin l) : i+s≠i+t := by
    rw [comm i s,comm i t]; exact fun e => st (add_inj i e)
  obtain ⟨D,yes,no,gd⟩ := InducedCycle.witness (ofFin I) zero (fun i => i+s) (fun i => i+t)
    (fun i => fixed _ _ cs) (fun i => fixed _ _ ct) apart
  have goodD : Good s t D := gd
  obtain ⟨j,shift⟩ := distinct_shift l (period_spec C B h).1.1 D yes no
  let R i := D (i+j)
  have goodR : Good s t R := rotate_good _ _ j _ goodD
  obtain ⟨embed,inj⟩ := lift_good L free C a B maps h acc sole s t z (su ▸ cu) (tv ▸ cv) four
  let M := restrict (ofFin (masks C)) (fun S => ¬Appears L S)
  let f (P : Fin l → Prop) (ok : Good s t P) := embed ⟨P,ok⟩
  have inject (P Q) (p q) (e : f P p=f Q q) : P=Q := congrArg Subtype.val (inj e)
  let blank : Fin l → Prop := fun _ => False
  have gb : Good s t blank := fun _ h => False.elim h
  have nonblank (P : Fin l → Prop) (y : ∃ i,P i) : blank≠P := by
    rintro e; obtain ⟨i,hi⟩ := y; exact Eq.mpr (congrFun e i) hi
  have yr : ∃ i,R i := by
    have sur := onto_self (ofFin I) (fun i => i+j) (add_inj j)
    obtain ⟨i,hi⟩ := yes; obtain ⟨x,ex⟩ := sur i
    change x+j=i at ex
    exact ⟨x,show D (x+j) by rw [ex]; exact hi⟩
  exact three_size M (f blank gb) (f D goodD) (f R goodR)
    (fun e => nonblank _ yes (inject blank D gb goodD e)) (fun e => nonblank _ yr (inject blank R gb goodR e))
    (fun e => shift (inject D R goodD goodR e))

theorem global_three (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L))
    (big : 10≤D.size) : 3≤missing L (cores L D) := by
  let C := cores L D
  change 3≤missing L C
  apply Nat.le_of_not_gt; intro low
  have word := nonempty_of_size L D (by omega)
  have sz : C.size+2=D.size := core_size L free word D
  obtain ⟨a,B,h,maps,_,acc,sole,⟨u,v,z,ne,cu,cv⟩,moved,ob⟩ := normal L free D word big
    (show missing L C≤D.size-2 by omega)
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have partition : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  change 2^r≤missing L C at ob
  have r1 : r≤1 := by
    apply Nat.le_of_not_gt; intro two
    have e : 2^2≤2^r := Nat.pow_le_pow_right (by decide) two; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  by_cases iu : orbit B.fromFun h u <;> by_cases iv : orbit B.fromFun h v
  · exact (Nat.not_le_of_gt low) (inner_three L free C a B maps h acc sole u v z ne cu cv iu iv (by change 4≤l; omega))
  · have := mixed_bound L free C a B maps h acc sole moved three u v z iu iv cu cv; omega
  · have := mixed_bound L free C a B maps h acc sole moved three v u z iv iu cv cu; omega
  · have b := two_outside L free C a B maps h acc sole u v z cu cv ne iu iv (by change r≤2; omega) (by change 2≤l; omega)
    change 2^(l-2)≤missing L C at b
    have e : 2^2≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega); omega
theorem upper (n : Nat) (big : 10≤n) (L : Lang Bool) (free : PrefixFree L)
    (B : Bijection (State L) (Fin n)) : AtMost (rev L) (2^(n-2)-2) := by
  have s := fin_size B
  have u := upper_of_missing L free (ofFin B) (by omega) (global_three L free _ (by omega))
  rw [s] at u; exact (show 1+2^(n-2)-3=2^(n-2)-2 by omega) ▸ u
#print axioms inner_three
#print axioms upper
end AnalyticUpper
