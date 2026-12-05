import LongCycles
namespace ExactUpper
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure CollisionOrbit CycleCoordinates InnerCollision OuterCollision Maximum AnalyticUpper Synchrony LongCycles
attribute [local instance] Classical.propDecidable

def Enough (l : Nat) := ∀ s t : Fin l,0<s.val → s.val<t.val →
  ∃ f : Fin 17 → {P // Good s t P},Function.Injective f
theorem exclude_inner (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (ne : u≠v) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (iu : orbit B.fromFun h u) (iv : orbit B.fromFun h v) (four : 4≤period C B h)
    (enough : Enough (period C B h)) : 17≤missing L C := by
  let E := coordinates C B h
  let s := E.fromFun ⟨u,iu⟩
  let t := E.fromFun ⟨v,iv⟩
  have su : (point B h s).val=u := congrArg Subtype.val (E.right_inv ⟨u,iu⟩)
  have tv : (point B h t).val=v := congrArg Subtype.val (E.right_inv ⟨v,iv⟩)
  have pos (r : Fin (period C B h)) (hz : tag L (!a) (point B h r).val=some z) : 0<r.val := by
    apply Nat.pos_of_ne_zero; intro eq
    have eh : (point B h r).val=h := by change iterate _ r.val h=h; rw [eq]; rfl
    rw [eh,(sole h).mpr rfl] at hz; contradiction
  rw [← su] at cu; rw [← tv] at cv
  have conclude (x y : Fin (period C B h)) (xy : x.val<y.val)
      (cx : tag L (!a) (point B h x).val=some z) (cy : tag L (!a) (point B h y).val=some z) :
      17≤missing L C := by
    obtain ⟨p,pi⟩ := enough x y (pos x cx) xy
    obtain ⟨f,fi⟩ := lift_good L free C a B maps h acc sole x y z cx cy four
    let I : Bijection (Fin 17) (Fin 17) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
    have le := size_le (ofFin I) (restrict (ofFin (masks C)) (fun s => ¬Appears L s)) (fun i => f (p i))
      (fun {_ _} e => pi (fi e))
    rw [fin_size] at le; exact le
  by_cases lt : s.val<t.val
  · exact conclude s t lt cu cv
  have n : s.val≠t.val := fun e => ne (su.symm.trans ((congrArg (fun i => (point B h i).val) (Fin.ext e)).trans tv))
  exact conclude t s (by omega) cv cu

def deficit (n : Nat) := if n%3=2 then 16 else 8

theorem lower_missing (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L)) (big : 18≤D.size)
    (cycles : ∀ l,D.size-5≤l → l≤D.size-2 → (16≤l → Enough l)) :
    deficit D.size≤missing L (cores L D) := by
  let C := cores L D
  change deficit D.size≤missing L C
  apply Nat.le_of_not_gt; intro low
  have kl : deficit D.size≤16 := by unfold deficit; split <;> decide
  have sz : C.size+2=D.size := core_size L free (nonempty_of_size L D (by omega)) D
  obtain ⟨a,B,h,maps,_,acc,sole,⟨u,v,z,ne,cu,cv⟩,moved,ob⟩ := normal L free D
    (nonempty_of_size L D (by omega)) (by omega) (show missing L C≤D.size-2 by omega)
  let r := (restrict C (fun x => ¬orbit B.fromFun h x)).size
  let l := period C B h
  have part : l+r=C.size := by have p := filter_partition C (orbit B.fromFun h); rw [cycle_size] at p; exact p
  change 2^r≤missing L C at ob
  have r3 : r≤3 := by
    apply Nat.le_of_not_gt; intro four
    have e : 2^4≤2^r := Nat.pow_le_pow_right (by decide) four; omega
  have three : 3≤(restrict C (orbit B.fromFun h)).size := by rw [cycle_size]; change 3≤l; omega
  have power : 2^4≤2^(l-2) := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases iu : orbit B.fromFun h u <;> by_cases iv : orbit B.fromFun h v
  · by_cases small : l≤15
    · have b := small_inner L free C a B maps h acc sole u v z ne cu cv iu iv (by change 7≤l; omega) small
      change CycleAudit.target l≤_ at b
      simp [CycleAudit.target,show ¬l<7 by omega,show ¬l<10 by omega] at b; omega
    · have b := exclude_inner L free C a B maps h acc sole u v z ne cu cv iu iv (by change 4≤l; omega)
        (cycles l (by omega) (by omega) (by omega)); omega
  · have b := mixed_bound L free C a B maps h acc sole moved three u v z iu iv cu cv; omega
  · have b := mixed_bound L free C a B maps h acc sole moved three v u z iv iu cv cu; omega
  · by_cases r2 : r≤2
    · have b := two_outside L free C a B maps h acc sole u v z cu cv ne iu iv r2 (by change 2≤l; omega)
      change 2^(l-2)≤_ at b; omega
    · have er : r=3 := by omega
      have ex : D.size%3=2 := by
        by_cases e : D.size%3=2
        · exact e
        · simp [deficit,e] at low; rw [er] at ob; omega
      have b := three_outside L free C a B maps h acc sole moved u v z ne cu cv iu iv r3
        (by change 3≤l; omega) (by change l%3=0; omega)
      change 2^r+l≤missing L C ∨ 2^(l-2)≤missing L C at b; rw [er] at b; omega

def Exact (n : Nat) :=
    (∀ L : Lang Bool,PrefixFree L → Bijection (State L) (Fin n) → AtMost (rev L) (BinaryWitness.claimed n)) ∧
    (∃ L : Lang Bool,PrefixFree L ∧ Nonempty (Bijection (State L) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (BinaryWitness.claimed n))))
theorem assemble (n : Nat) (big : 18≤n) (cycles : ∀ l,n-5≤l → l≤n-2 → (16≤l → Enough l)) : Exact n := by
  refine ⟨?_,BinaryWitness.attained n (by omega)⟩
  intro L free B
  have sz := fin_size B
  have bd := lower_missing L free (ofFin B) (by omega) (by rw [sz]; exact cycles)
  have u := upper_of_missing L free (ofFin B) (by omega) bd
  rw [sz] at u
  have eq : 1+2^(n-2)-deficit n=BinaryWitness.claimed n := by
    unfold deficit BinaryWitness.claimed; split <;> omega
  exact eq ▸ u
theorem exact_tail (n) (big : 258≤n) : Exact n := by
  apply assemble n (by omega)
  intro l lo hi _; exact large l (by omega)
#print axioms exact_tail
end ExactUpper
