import InducedCycle
namespace CollisionOrbit
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit UniqueExit NearStructure
attribute [local instance] Classical.propDecidable

theorem two_families (A : Catalog X) (B : Catalog Y) (C : Catalog Z)
    (f : X → Z) (g : Y → Z) (fi : Function.Injective f) (gi : Function.Injective g)
    (dis : ∀ x y,f x≠g y) : A.size+B.size≤C.size := by
  have nf : (A.items.map f).Nodup := List.Pairwise.map _ (fun _ _ h e => h (fi e)) A.distinct
  have ng : (B.items.map g).Nodup := List.Pairwise.map _ (fun _ _ h e => h (gi e)) B.distinct
  have nd : (A.items.map f++B.items.map g).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nf,ng,?_⟩
    intro _ hf _ hg
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hg
    exact dis x y
  have le := nd.length_le_of_subset (fun _ _ => C.covers _)
  simpa only [Catalog.size,List.length_append,List.length_map] using le

theorem orbit_shift (C : Catalog X) (B : Bijection X X) (h x : X) (j) :
    orbit B.fromFun h (iterate B.fromFun j x) ↔ orbit B.fromFun h x := by
  constructor
  · intro hx
    have forward (t) (y) (hy : orbit B.fromFun h y) : orbit B.fromFun h (iterate B.toFun t y) := by
      induction t generalizing y with
      | zero => exact hy
      | succ t ih => exact ih _ (forward_closed C B _ _ hy)
    simpa only [restore] using forward j _ hx
  · rintro ⟨t,rfl⟩; exact ⟨j+t,iterate_add _ _ _ _⟩

theorem filter_partition (C : Catalog X) (P : X → Prop) :
    (restrict C P).size+(restrict C (fun x => ¬P x)).size=C.size := by
  rw [restrict_size,restrict_size]; exact complement_count _ _
theorem exp_gt (n : Nat) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem obstruction (L : Lang Bool) (free : PrefixFree L) (a) (B : Bijection (Core L) (Core L))
    (maps : ∀ x,tag L a x=some (B.toFun x)) (h) (acc : exit L (!a) h)
    (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (u v z : Core L) (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z)
    (S : Mask (Core L)) (large : ¬Thin S)
    (bad : ∀ j, ¬S (iterate B.fromFun j h) →
      ¬(S (iterate B.fromFun j u) ↔ S (iterate B.fromFun j v))) : ¬Appears L S := by
  intro yes
  obtain ⟨w,_,rfl⟩ := yes
  rcases forms L free a B maps w with empty|⟨j,eq⟩|⟨j,t,ne,eq⟩
  · apply large; rw [empty]; exact fun _ _ h => False.elim h
  · apply large; rw [eq]; apply thin_shift
    exact fun x y hx hy => ((seed_single L free _ _ acc sole x).mp hx).trans
      ((seed_single L free _ _ acc sole y).mp hy).symm
  · have readAt x : column L w (iterate B.fromFun j x) ↔ val (column L t) (tag L (!a) x) := by
      rw [eq]; simp only [transported,restore]; exact tail_rule _ _ _ _ ne
    have hole := readAt h; rw [(sole h).mpr rfl] at hole
    have hu := readAt u; have hv := readAt v; rw [cu] at hu; rw [cv] at hv
    exact bad j (fun hit => hole.mp hit) (hu.trans hv.symm)

theorem mixed_count (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (moved : B.fromFun h≠h)
    (three : 3≤(restrict C (orbit B.fromFun h)).size)
    (u v z : Core L) (inside : orbit B.fromFun h u) (outside : ¬orbit B.fromFun h v)
    (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z) :
    2^(restrict C (fun x => ¬orbit B.fromFun h x)).size+(restrict C (orbit B.fromFun h)).size≤missing L C := by
  classical
  let circ := orbit B.fromFun h
  let I := restrict C circ
  let O := restrict C (fun x => ¬circ x)
  let U := ofFin (masks O)
  let M := restrict (ofFin (masks C)) (fun s => ¬Appears L s)
  let full (t : Mask {x // ¬circ x}) (x : Core L) : Prop :=
    if p : circ x then True else t ⟨x,p⟩
  have hh t x (hx : circ x) : full t x := by simp [full,hx]
  let f (t) : {s // ¬Appears L s} := ⟨full t,missing_full_cycle L free C a B maps h
    ((sole h).mpr rfl) moved _ (hh t)⟩
  have fi : Function.Injective f := by
    intro t s e; funext x
    have eq := congrFun (congrArg Subtype.val e) x.val
    change full t x.val=full s x.val at eq; simpa only [full,dif_neg x.property] using eq
  let one (y : {x // circ x}) (x : Core L) := circ x ∧ x≠y.val
  have uh : u≠h := by intro eq; subst u; rw [(sole h).mpr rfl] at cu; contradiction
  have large y : ¬Thin (one y) := by
    intro small
    let xs := I.items.erase y
    have sub (x : {x // circ x}) (hx : x∈xs) : one y x.val :=
      ⟨x.property,fun e => I.distinct.not_mem_erase ((Subtype.ext e : x=y) ▸ hx)⟩
    have length : xs.length≤1 := by
      cases e : xs with
      | nil => simp
      | cons x tail =>
        have nd : (x::tail).Nodup := e ▸ I.distinct.erase y
        cases tail with
        | nil => simp
        | cons z tl =>
          have ex : x∈xs := by simp [e]
          have ez : z∈xs := by simp [e]
          have eq : x=z := Subtype.ext (small _ _ (sub _ ex) (sub _ ez))
          exact False.elim ((List.nodup_cons.mp nd).1 (by simp [eq]))
    have len := (List.perm_cons_erase (I.covers y)).length_eq
    change 3≤I.items.length at three
    change I.items.length=xs.length+1 at len
    omega
  have miss y : ¬Appears L (one y) := by
    apply obstruction L free a B maps h acc sole u v z cu cv _ (large y)
    intro j hole
    have hx := (orbit_shift C B h h j).mpr ⟨0,rfl⟩
    have hy : iterate B.fromFun j h=y.val := Classical.byContradiction (fun ne => hole ⟨hx,ne⟩)
    have eu : one y (iterate B.fromFun j u) :=
      ⟨(orbit_shift C B h u j).mpr inside,fun e => uh (iter_inj (flip B) j (e.trans hy.symm))⟩
    exact fun iff => outside ((orbit_shift C B h v j).mp ((iff.mp eu).1))
  let g (y) : {s // ¬Appears L s} := ⟨one y,miss y⟩
  have gi : Function.Injective g := by
    intro y z e; apply Subtype.ext; apply Classical.byContradiction; intro ne
    have eq := congrFun (congrArg Subtype.val e) y.val
    exact (Eq.mpr eq (show one z y.val from ⟨y.property,ne⟩)).2 rfl
  have dis x y (e : f x=g y) : False := by
    have eq := congrFun (congrArg Subtype.val e) y.val
    exact (Eq.mp eq (hh x _ y.property)).2 rfl
  have le := two_families U I M f g fi gi dis
  have su : U.size=2^O.size := fin_size _
  have sm : M.size=missing L C := rfl
  have sum : I.size+O.size=C.size := filter_partition _ _
  rw [su,sm] at le; exact le

theorem mixed_bound (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (h) (acc : exit L (!a) h) (sole : ∀ x,tag L (!a) x=none ↔ x=h)
    (moved : B.fromFun h≠h)
    (three : 3≤(restrict C (orbit B.fromFun h)).size)
    (u v z : Core L) (inside : orbit B.fromFun h u) (outside : ¬orbit B.fromFun h v)
    (cu : tag L (!a) u=some z) (cv : tag L (!a) v=some z) :
    C.size<missing L C := by
  have p := filter_partition C (orbit B.fromFun h)
  have b := mixed_count L free C a B maps h acc sole moved three u v z inside outside cu cv
  have e := exp_gt (restrict C (fun x => ¬orbit B.fromFun h x)).size
  omega
#print axioms obstruction
#print axioms mixed_bound
end CollisionOrbit
