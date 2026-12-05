import UniqueExit
namespace NearStructure
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit
def Collides (L : Lang Bool) (b : Bool) :=
  ∃ u v z, u≠v ∧ tag L b u=some z ∧ tag L b v=some z
theorem seed_single (L : Lang Bool) (free : PrefixFree L) (b h) (acc : exit L b h)
    (sole : ∀ x,tag L b x=none ↔ x=h) (x) : exit L b x ↔ x=h :=
  ⟨fun hx => (sole x).mp (seed_exits L free _ x hx),fun eq => eq ▸ acc⟩

theorem collision_needed (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (four : 4≤C.size) (few : missing L C<2^(C.size-4))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h) : Collides L (!a) := by
  classical
  apply Classical.byContradiction; intro no
  have thin (w : List Bool) : Thin (column L w) := by
    induction w with
    | nil => exact fun x _ hit => False.elim (no_empty L free x hit)
    | cons c w ih =>
      by_cases eq : c=a
      · subst c; exact fun x y hx hy => iter_inj B 1 (ih _ _ ((stays _ _ _ _ (maps x) w).mp hx)
            ((stays _ _ _ _ (maps y) w).mp hy))
      have other : c=(!a) := by cases c <;> cases a <;> simp_all
      subst c
      cases w with
      | nil => exact fun x y hx hy => ((seed_single L free _ _ acc sole x).mp hx).trans ((seed_single L free _ _ acc sole y).mp hy).symm
      | cons d w =>
        intro x y hx hy
        rw [tail_rule L _ _ _ (by simp)] at hx hy
        cases ex : tag L (!a) x with
        | none => rw [ex] at hx; exact False.elim hx
        | some z =>
          cases ey : tag L (!a) y with
          | none => rw [ey] at hy; exact False.elim hy
          | some t =>
            rw [ex] at hx; rw [ey] at hy
            have ze := ih _ _ hx hy; subst t
            exact Classical.byContradiction (fun ne => no ⟨x,y,z,ne,ex,ey⟩)
  have le := many_middle L C four (fun w => Or.inl (thin w)); omega

theorem moved_needed (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (four : 4≤C.size) (few : missing L C<2^(C.size-4))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h) : B.fromFun h≠h := by
  intro fix
  have iter (j) : iterate B.fromFun j h=h := by
    induction j with
    | zero => rfl
    | succ j ih => change iterate B.fromFun j (B.fromFun h)=h; rw [fix,ih]
  have hitThin (S : Mask (Core L)) (yes : Appears L S) (hit : S h) : Thin S := by
    have whole x (hx : orbit B.fromFun h x) : S x := by
      obtain ⟨j,rfl⟩ := hx; rwa [iter]
    obtain ⟨j,rfl⟩ := full_orbit L free a B maps h ((sole h).mpr rfl) S whole yes
    apply thin_shift
    exact fun x y hx hy => ((seed_single L free _ _ acc sole x).mp hx).trans
      ((seed_single L free _ _ acc sole y).mp hy).symm
  classical
  let O := restrict C (fun x => x≠h)
  have sz : O.size+1=C.size := by
    let p := fun x => decide (x≠h)
    have perm := List.perm_cons_erase (C.covers h)
    have e := perm.countP_congr (p:=p) (p':=p) (fun _ _ => rfl)
    have rest : (C.items.erase h).countP p=(C.items.erase h).length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_eq_length_iff.mpr; intro x hx
      apply decide_eq_true; intro eq; subst x; exact C.distinct.not_mem_erase hx
    have len := perm.length_eq
    rw [show O.size=C.items.countP p from restrict_size _ _]
    have no : p h=false := by simp [p]
    simp only [List.countP_cons,no,Bool.false_eq_true,if_false,Nat.add_zero] at e
    rw [e,rest]; exact len.symm
  let U := ofFin (masks O)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let fill (u : Mask {x // x≠h}) (x : Core L) : Prop := if p : x=h then True else u ⟨x,p⟩
  have fh u : fill u h := by simp [fill]
  have inj : Function.Injective fill := by
    intro u v e; funext x; have t := congrFun e x.val; simpa only [fill,dif_neg x.property] using t
  let sets := M.items.map Subtype.val
  have sub : U.items.map fill ⊆ (fun x => x=h)::sets := by
    intro S hs; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    by_cases yes : Appears L (fill u)
    · apply List.mem_cons.mpr; left; funext x
      exact propext ⟨fun hx => hitThin _ yes (fh _) _ _ hx (fh _),fun eq => eq ▸ fh _⟩
    · apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨_,M.covers ⟨_,yes⟩,rfl⟩
  have nd : (U.items.map fill).Nodup := List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq)) U.distinct
  have le := nd.length_le_of_subset sub
  have eu : U.items.length=2^O.size := fin_size _
  have em : M.items.length=missing L C := rfl
  simp only [sets,List.length_map,List.length_cons,eu,em] at le
  have p : 2^(C.size-4)≤2^O.size := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2^(C.size-4)*2≤2^O.size := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos (C.size-4)
  omega

theorem powers (k : Nat) (big : 8≤k) : k<2^(k-4) ∧ 4*(k+2)<2^k := by
  obtain ⟨d,rfl⟩ : ∃ d,k=8+d := ⟨k-8,by omega⟩
  clear big
  induction d with
  | zero => decide
  | succ d ih =>
    change (8+d)+1<2^((8+d)+1-4) ∧ 4*((8+d)+1+2)<2^((8+d)+1)
    rw [show (8+d)+1-4=(8+d-4)+1 by omega,Nat.pow_succ,Nat.pow_succ]; omega

attribute [local instance] Classical.propDecidable
theorem normal (L : Lang Bool) (free : PrefixFree L) (D : Catalog (State L)) (nonemptyL : ∃ w,L w)
    (big : 10≤D.size) (few : missing L (cores L D)≤D.size-2) :
    let C := cores L D
    ∃ (a : Bool) (B : Bijection (Core L) (Core L)) (h : Core L),
      (∀ x,tag L a x=some (B.toFun x)) ∧ ¬Permutes L (!a) ∧ exit L (!a) h ∧
      (∀ x,tag L (!a) x=none ↔ x=h) ∧ Collides L (!a) ∧ B.fromFun h≠h ∧
      2^(restrict C (fun x => ¬orbit B.fromFun h x)).size≤missing L C := by
  let C := cores L D
  have sz : C.size+2=D.size := core_size L free nonemptyL D
  have bd := powers C.size (by omega)
  change missing L C≤_ at few
  have few' : missing L C≤C.size := by omega
  have q := C.index.fromFun ⟨0,by omega⟩
  obtain ⟨a,⟨B,maps⟩,other⟩ := unique_permutation L free C q (by omega)
  obtain ⟨h,acc,sole⟩ := sole_exit L free C (by omega) few' (by omega) a B maps q
  have moved := moved_needed L free C (by omega) (by omega) a B maps h acc sole
  exact ⟨a,B,h,maps,other,acc,sole,collision_needed L free C (by omega) (by omega) a B maps h acc sole,
    moved,outside_bound L free C a B maps h ((sole h).mpr rfl) moved⟩
#print axioms collision_needed
#print axioms moved_needed
#print axioms normal
end NearStructure
