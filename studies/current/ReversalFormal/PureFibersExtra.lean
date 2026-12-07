import ReversalFormal.PureFiberCount

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand
open scoped Pointwise
section Fibers
variable {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m))

private theorem card_sum_families {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A → C) (g : B → C) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ a b, f a≠g b) : Nat.card A+Nat.card B≤Nat.card C := by
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective _ (hf.sumElim hg hfg)

/-- Add any separately encoded family whose weights avoid those of the three base families. -/
theorem pure_additional_family (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0)
    {B : Type*} [Finite B] (b : B → Finset (ZMod m)) (bi : Function.Injective b)
    (bv : ∀ x, CircularValid s t (b x)) (bw : ∀ x, Nat.card H+1<(b x).card) :
    1+(m+H.index)+Nat.card B ≤ Nat.card (CircularCuts s t) := by
  classical
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  let e : Unit → CircularCuts s t := fun _ => ⟨∅,valid_empty s t⟩
  let p : ZMod m → CircularCuts s t :=
    fun x => ⟨fullPlus H t x,fullPlus_valid H s t hs hS hT hTT x⟩
  let q : (ZMod m ⧸ H) → CircularCuts s t := fun c => ⟨fullFiber H c,fullFiber_valid H s t hS hT c⟩
  let B' : B → CircularCuts s t := fun x => ⟨b x,bv x⟩
  let w : CircularCuts s t → Nat := fun x => x.val.card
  have eW (x : Unit) : w (e x)=0 := Finset.card_empty
  have pW (x : ZMod m) : w (p x)=Nat.card H+1 := fullPlus_card H t x hT
  have qW (x : ZMod m ⧸ H) : w (q x)=Nat.card H := fullFiber_card H x
  have bW (x : B) : Nat.card H+1 < w (B' x) := bw x
  have hp : Function.Injective p := fun _ _ ex =>
    fullPlus_injective H s t hs hS hT (congrArg Subtype.val ex)
  have hq : Function.Injective q := fun _ _ ex =>
    fullFiber_injective H (congrArg Subtype.val ex)
  have hb : Function.Injective B' := fun _ _ ex => bi (congrArg Subtype.val ex)
  have h0 : 0<Nat.card H := Finite.card_pos
  let R := Sum.elim p q
  have Rinj : Function.Injective R :=
    hp.sumElim hq (fun x y h => by have E := congrArg w h; rw [pW,qW] at E; omega)
  let A := Sum.elim e R
  have ei : Function.Injective e := fun _ _ _ => Subsingleton.elim _ _
  have Ainj : Function.Injective A := ei.sumElim
    Rinj (fun x y h => by
      have E := congrArg w h
      cases y with
      | inl z => change w (e x)=w (p z) at E; rw [eW x,pW z] at E; omega
      | inr z => change w (e x)=w (q z) at E; rw [eW x,qW z] at E; omega)
  have K := card_sum_families A B' Ainj hb (fun x y h => by
    have E := congrArg w h
    have L := bW y
    rcases x with x|x|x
    · change w (e x)=w (B' y) at E; rw [eW x] at E; omega
    · change w (p x)=w (B' y) at E; rw [pW] at E; omega
    · change w (q x)=w (B' y) at E; rw [qW] at E; omega)
  have eq : Nat.card (ZMod m ⧸ H)=H.index := rfl
  have eU : Nat.card Unit=1 := by simp
  simpa only [Nat.card_sum,eU,Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card,eq] using K

/-- The extra family with two independent predecessor points. -/
noncomputable def twoOutliers (s t : ZMod m) : Finset (ZMod m) := by
  classical exact insert 0 (insert (s+s) (fullFiber H (qMap H t)))

private theorem twoOutliers_props (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0)
    (h2 : s+s≠0) (h3 : (s+s)+s≠0) :
    CircularValid s t (twoOutliers H s t) ∧
    (twoOutliers H s t).card = Nat.card H+2 ∧
    (twoOutliers H s t).filter (fun x => x+t∈twoOutliers H s t)={0,s+s} := by
  classical
  let A := twoOutliers H s t
  have mem (z : ZMod m) : z∈A ↔ z=0 ∨ z=s+s ∨ qMap H z=qMap H t := by
    simp [A,twoOutliers]
  have q2 : qMap H (s+s)=0 := by rw [map_add,hS,add_zero]
  have m0 : (0 : ZMod m)∉fullFiber H (qMap H t) := by simpa using Ne.symm hT
  have m2 : s+s∉fullFiber H (qMap H t) := by simpa [q2] using Ne.symm hT
  have hC : A.card=Nat.card H+2 := by
    have m1 : (0 : ZMod m) ∉ insert (s+s) (fullFiber H (qMap H t)) := by
      change ¬ (0 : ZMod m) ∈ insert (s+s) (fullFiber H (qMap H t))
      rw [Finset.mem_insert]
      exact fun e => e.elim h2.symm m0
    rw [show A=insert 0 (insert (s+s) (fullFiber H (qMap H t))) from rfl,
      Finset.card_insert_of_notMem m1,Finset.card_insert_of_notMem m2,fullFiber_card]
  have adj (z : ZMod m) (e : z=0 ∨ z=s+s) : (z+s∉A) ∧ z+t∈A := by
    have q0 : qMap H z=0 := by rcases e with rfl|rfl <;> simp [q2]
    refine ⟨?_,(mem _).2 (Or.inr (Or.inr (by rw [map_add,q0,zero_add])))⟩
    intro L
    rcases (mem _).1 L with L|L|L
    · rcases e with rfl|rfl
      · exact hs (by simpa using L)
      · exact h3 L
    · rcases e with rfl|rfl
      · rw [zero_add] at L
        exact hs (add_left_cancel (L.symm.trans (add_zero s).symm))
      · exact hs (add_left_cancel (L.trans (add_zero _).symm))
    · rw [map_add,q0,hS,add_zero] at L
      exact hT L.symm
  have fiber (z : ZMod m) (e : qMap H z=qMap H t) : (z+s∈A) ∧ z+t∉A := by
    refine ⟨(mem _).2 (Or.inr (Or.inr (by rw [map_add,hS,add_zero,e]))),?_⟩
    intro L
    rcases (mem _).1 L with L|L|L
    · have Q := congrArg (qMap H) L
      rw [map_add,e,map_zero] at Q
      exact hTT Q
    · have Q := congrArg (qMap H) L
      rw [map_add,e,q2] at Q
      exact hTT Q
    · rw [map_add,e] at L
      exact hT (add_left_cancel (L.trans (add_zero _).symm))
  refine ⟨?_,hC,?_⟩
  · intro z hz
    rcases (mem z).1 hz with h|h|h
    · obtain ⟨U,V⟩ := adj z (Or.inl h)
      exact ⟨fun J => (U J).elim, fun J => (J V).elim⟩
    · obtain ⟨U,V⟩ := adj z (Or.inr h)
      exact ⟨fun J => (U J).elim, fun J => (J V).elim⟩
    · obtain ⟨U,V⟩ := fiber z h
      exact ⟨fun _ => V, fun _ => U⟩
  · ext z
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨J,K⟩
      rcases (mem z).1 J with E|E|E
      · exact Or.inl E
      · exact Or.inr E
      · exact ((fiber z E).2 K).elim
    · intro E
      refine ⟨(mem z).2 ?_,(adj z E).2⟩
      rcases E with E|E
      · exact Or.inl E
      · exact Or.inr (Or.inl E)

private theorem edgeSites_translate (t a : ZMod m) (A : Finset (ZMod m)) :
    (a +ᵥ A).filter (fun z => z+t∈a +ᵥ A) =
      a +ᵥ (A.filter (fun z => z+t∈A)) := by
  classical
  ext z
  have e : a+(z-a)=z := by rw [add_comm]; exact sub_add_cancel z a
  set u := z-a
  rw [←e]
  simp only [Finset.mem_filter,add_assoc,Finset.add_mem_vadd_finset_iff]

theorem pure_two_outliers (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0)
    (h2 : s+s≠0) (h3 : (s+s)+s≠0) (hm : 17≤m) (hg : 3≤H.index) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  classical
  let A := twoOutliers H s t
  obtain ⟨hv,hweight,he⟩ := twoOutliers_props H s t hs hS hT hTT h2 h3
  let S := AddAction.stabilizer (ZMod m) A
  let T := AddAction.stabilizer (ZMod m) ({0,s+s} : Finset (ZMod m))
  have L : S≤T := by
    intro a ha
    have ea := AddAction.mem_stabilizer_iff.1 ha
    have eq := edgeSites_translate t a A
    rw [ea,he] at eq
    exact AddAction.mem_stabilizer_iff.2 eq.symm
  have cd : Nat.card T∣2 := by
    have D := stabilizer_dvd_weight ({0,s+s} : Finset (ZMod m))
    simpa [T,Finset.card_pair h2.symm] using D
  have b : Nat.card S≤2 := (AddSubgroup.card_le_of_le L).trans (Nat.le_of_dvd (by decide) cd)
  let O := AddAction.orbit (ZMod m) A
  letI : Fintype O := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  have eq : Nat.card O * Nat.card S=m := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card] using
      AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup (ZMod m) A
  have lb : m≤Nat.card O*2 := by
    nth_rw 1 [←eq]
    exact Nat.mul_le_mul_left (Nat.card O) b
  have cc := pure_additional_family H s t hs hS hT hTT (fun x : O => x.val)
    Subtype.val_injective
    (fun x => by
      obtain ⟨a,ha⟩ := AddAction.mem_orbit_iff.1 x.prop
      exact ha ▸ valid_translate s t a A hv)
    (fun x => by rw [translated_weight x.prop,hweight]; omega)
  omega

end Fibers
end ReversalFormal.ShortestCircular
