import ExitOrbit
namespace UniqueExit
open CanonicalReversal FiniteResidual BinaryReduction ExitOrbit
def Thin (S : Mask X) := ∀ x y,S x → S y → x=y
def CoThin (S : Mask X) := Thin (fun x => ¬S x)
theorem iter_inj (B : Bijection X X) (j) : Function.Injective (iterate B.toFun j) := by
  intro x y eq
  have e := congrArg (iterate B.fromFun j) eq
  simpa only [show ∀ z,iterate B.fromFun j (iterate B.toFun j z)=z from restore (flip B) j] using e

theorem thin_shift (B : Bijection X X) (j) (S : Mask X) (h : Thin S) :
    Thin (transported B j S) := fun _ _ u v => iter_inj B j (h _ _ u v)
theorem co_shift (B : Bijection X X) (j) (S : Mask X) (h : CoThin S) :
    CoThin (transported B j S) := fun _ _ u v => iter_inj B j (h _ _ u v)
theorem co_back (B : Bijection X X) (j) (S : Mask X) (h : CoThin (transported B j S)) :
    CoThin S := by
  intro x y u v
  have p (z) (q : ¬S z) : ¬transported B j S (iterate B.fromFun j z) := by
    simpa only [transported,restore] using q
  have e := congrArg (iterate B.toFun j) (h _ _ (p x u) (p y v))
  simpa only [restore] using e

def almostFull : Unit ⊕ X → Mask X
  | .inl _ => fun _ => True
  | .inr y => fun x => x≠y
theorem almost_co (i : Unit ⊕ X) : CoThin (almostFull i) := by
  cases i with
  | inl u => intro x y h; exact False.elim (h trivial)
  | inr z => intro x y h j; simp [almostFull] at h j; exact h.trans j.symm
theorem almost_inj : Function.Injective (@almostFull X) := by
  intro i j e
  cases i with
  | inl u =>
    cases j with
    | inl v => cases u; cases v; rfl
    | inr v => have h := congrFun e v; simp [almostFull] at h
  | inr u =>
    cases j with
    | inl v => have h := congrFun e u; simp [almostFull] at h
    | inr v =>
      have h := congrFun e u
      simp [almostFull] at h
      rw [h]

theorem dichotomy (L : Lang Bool) (free : PrefixFree L) (a) (B : Bijection (Core L) (Core L))
    (maps : ∀ x,tag L a x=some (B.toFun x)) (co : CoThin (exit L (!a))) (w) :
    Thin (column L w) ∨ CoThin (column L w) := by
  rcases forms L free a B maps w with z|⟨j,e⟩|⟨j,v,ne,e⟩
  · left; rw [z]; exact fun _ _ h => False.elim h
  · right; rw [e]; exact co_shift _ _ _ co
  · left; rw [e]; apply thin_shift
    have excl (x) (sx : column L ((!a)::v) x) : ¬exit L (!a) x := by
      intro h; rw [tail_rule L _ _ _ ne,seed_exits L free _ x h] at sx; exact sx
    exact fun x y sx sy => co _ _ (excl x sx) (excl y sy)

theorem many_middle (L : Lang Bool) (C : Catalog (Core L)) (four : 4≤C.size)
    (dich : ∀ w, Thin (column L w) ∨ CoThin (column L w)) : 2^(C.size-4)≤missing L C := by
  classical
  let E := C.index
  let mk (u : Fin (C.size-4) → Prop) (x : Core L) : Prop :=
    let i := (E.toFun x).val
    if e : i<4 then i<2 else u ⟨i-4,by have hi : i<C.size := (E.toFun x).isLt; omega⟩
  let pt (j : Nat) (h : j<C.size) := E.fromFun ⟨j,h⟩
  have atPt u j h : mk u (pt j h)=(if e : j<4 then j<2 else u ⟨j-4,by omega⟩) := by
    simp only [mk,pt,E.right_inv]
  have no (u) : ¬Appears L (mk u) := by
    rintro ⟨w,_,e⟩
    have d := dich w; rw [e] at d
    have different (i j : Nat) (hi hj) (ij : i≠j) : pt i hi≠pt j hj := by
      intro eq; have hh := congrArg (fun x => (E.toFun x).val) eq; simp [pt,E.right_inv] at hh; contradiction
    rcases d with t|t
    · exact different 0 1 (by omega) (by omega) (by decide)
        (t _ _ (by simp [atPt]) (by simp [atPt]))
    · exact different 2 3 (by omega) (by omega) (by decide)
        (t _ _ (by simp [atPt]) (by simp [atPt]))
  let g (u) : {s // ¬Appears L s} := ⟨mk u,no u⟩
  have inj : Function.Injective g := by
    intro u v eq
    funext i
    have lt : i.val+4<C.size := by have := i.isLt; omega
    have ee := congrFun (congrArg Subtype.val eq) (pt (i.val+4) lt)
    change mk u _=mk v _ at ee
    simpa only [atPt,dif_neg (by omega : ¬i.val+4<4),Nat.add_sub_cancel] using ee
  let I : Bijection (Fin (C.size-4)) (Fin (C.size-4)) := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  have le := size_le (ofFin (masks (ofFin I))) (restrict (ofFin (masks C)) (fun s => ¬Appears L s)) g inj
  rw [fin_size,fin_size] at le
  exact le

theorem two_exits (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L)) (four : 4≤C.size)
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (x y : Core L) (ne : x≠y) (outx : tag L (!a) x=none) (outy : tag L (!a) y=none) :
    C.size+1≤missing L C ∨ 2^(C.size-4)≤missing L C := by
  classical
  by_cases found : ∃ S,Appears L S ∧ CoThin S
  · right
    obtain ⟨S,⟨w,_,rfl⟩,thin⟩ := found
    have co : CoThin (exit L (!a)) := by
      rcases forms L free a B maps w with z|⟨j,e⟩|⟨j,v,h,e⟩
      · rw [z] at thin; exact False.elim (ne (thin x y id id))
      · rw [e] at thin; exact co_back _ _ _ thin
      · rw [e] at thin
        have t := co_back _ _ _ thin
        have nx : ¬column L ((!a)::v) x := by rw [tail_rule L _ _ _ h,outx]; exact id
        have ny : ¬column L ((!a)::v) y := by rw [tail_rule L _ _ _ h,outy]; exact id
        exact False.elim (ne (t _ _ nx ny))
    exact many_middle L C four (dichotomy L free a B maps co)
  · left
    let f (i : Unit ⊕ Core L) : {s // ¬Appears L s} :=
      ⟨almostFull i,fun yes => found ⟨_,yes,almost_co i⟩⟩
    have inj : Function.Injective f := fun {_ _} e => almost_inj (congrArg Subtype.val e)
    have le := size_le (ofFin (addOne C.index)) (restrict (ofFin (masks C)) (fun s => ¬Appears L s)) f inj
    rw [fin_size] at le
    exact le

theorem sole_exit (L : Lang Bool) (free : PrefixFree L) (C : Catalog (Core L))
    (four : 4≤C.size) (few : missing L C≤C.size) (budget : missing L C<2^(C.size-4))
    (a) (B : Bijection (Core L) (Core L)) (maps : ∀ x,tag L a x=some (B.toFun x))
    (q : Core L) : ∃ h,exit L (!a) h ∧ ∀ x,tag L (!a) x=none ↔ x=h := by
  obtain ⟨h,accept⟩ := has_exit L free q a ⟨B,maps⟩
  have out := seed_exits L free (!a) h accept
  refine ⟨h,accept,fun x => ⟨fun hx => ?_,fun e => e ▸ out⟩⟩
  apply Classical.byContradiction; intro ne
  rcases two_exits L free C four a B maps x h ne hx out with low|high <;> omega
#print axioms two_exits
#print axioms sole_exit
end UniqueExit
