import ReversalFormal.CrossMergeShadow

namespace ReversalFormal.InternalMergeEntropy

def Legal {A : Type} (q r : A → A) (b : A → Bool) : Prop :=
  ∀ x, b x=true → b (q x)≠b (r x)

def flip {A : Type} (b mask : A → Bool) : A → Bool :=
  fun x=> Bool.xor (b x) (mask x)

/-- A selected anchor preserves its constraint if both of its reads
are flipped together. A newly selected anchor must also have had
opposite read values before the flip. -/
theorem legal_flip {A : Type} (q r : A → A) (b m : A → Bool)
    (ok : Legal q r b)
    (lock : ∀ x, b x = true → m (q x) = m (r x))
    (activate : ∀ x, b x = false → m x = true →
      b (q x) ≠ b (r x) ∧ m (q x) = m (r x)) :
    Legal q r (flip b m) := by
  intro x X
  have H : b (q x)≠b (r x) ∧ m (q x)=m (r x) := by
    cases hx : b x with
    | true => exact ⟨ok x hx,lock x hx⟩
    | false =>
      have hm : m x=true := by simpa [flip,hx] using X
      exact activate x hx hm
  change Bool.xor (b (q x)) (m (q x)) ≠ Bool.xor (b (r x)) (m (r x))
  rw [H.2]
  have cancel : ∀ a b c : Bool, Bool.xor a c = Bool.xor b c → a=b := by decide
  exact fun E=>H.1 (cancel _ _ _ E)

section Match
variable {A I : Type} [Fintype I] [DecidableEq A]

noncomputable def toggled (E : I → Finset A) (h : I → Bool) (a : A) : Bool := by
  classical exact decide (∃ i, h i=true ∧ a∈E i)

theorem flip_cube {q r : A → A} {b : A → Bool}
    (E : I → Finset A) (pick : I → A) (ok : Legal q r b)
    (pt : ∀ i, pick i∈E i)
    (dis : ∀ i j, pick i∈E j → i=j)
    (lock : ∀ x, b x=true → ∀ i, q x∈E i ↔ r x∈E i)
    (activate : ∀ x, b x=false → (∃ i, x∈E i) →
      b (q x)≠b (r x) ∧ ∀ i, q x∉E i ∧ r x∉E i) :
    ∃ f : (I → Bool) → {c : A → Bool // Legal q r c}, Function.Injective f := by
  classical
  have good (h : I→Bool) : Legal q r (flip b (toggled E h)) := by
    apply legal_flip _ _ _ _ ok
    · intro x X
      simp only [toggled]
      congr 1
      simp only [lock x X]
    · intro x X M
      have E' : ∃ i, x∈E i := by
        obtain ⟨i,_,I⟩ := of_decide_eq_true M
        exact ⟨i,I⟩
      obtain ⟨K,L⟩ := activate x X E'
      exact ⟨K,by simp [toggled,fun i=>(L i).1,fun i=>(L i).2]⟩
  let f (h : I→Bool) : {c : A→Bool // Legal q r c} := ⟨_,good h⟩
  refine ⟨f,?_⟩
  intro h h' eq
  funext i
  have v (z : I→Bool) : toggled E z (pick i)=z i := by
    have V : (∃ j, z j=true ∧ pick i∈E j) ↔ z i=true := by
      constructor
      · rintro ⟨j,H,J⟩; rwa [dis i j J] at *
      · intro Z; exact ⟨i,Z,pt i⟩
    cases H : z i <;> simp [toggled,V,H]
  have B := congrArg (fun w : {c : A→Bool // Legal q r c}=>w.val (pick i)) eq
  change Bool.xor (b (pick i)) (toggled E h (pick i)) =
    Bool.xor (b (pick i)) (toggled E h' (pick i)) at B
  rw [v,v] at B
  have cancel : ∀ a b c : Bool, Bool.xor a b = Bool.xor a c → b=c := by decide
  exact cancel _ _ _ B

end Match

open ReversalFormal ExitObstructions
variable {Q : Type} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- Count against actual core masks. Labels in C are the sites of the
exit cycle, and q,r are actual rotations by the merger offsets. -/
theorem internal_shadow_bound
    (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (s t : ℤ)
    (hm : D.step ((p^s) h).val (!a)=D.step ((p^t) h).val (!a))
    (hl : 4≤Nat.card (PairOrbits.Points p h)) :
    let C := PairOrbits.Points p h
    let J := {z : F.CoreState D // z∉PairOrbits.Points p h}
    let q := (p^s).subtypePerm (fun z=>PairOrbits.points_shift_iff p h z s)
    let r := (p^t).subtypePerm (fun z=>PairOrbits.points_shift_iff p h z t)
    Nat.card {b : C→Bool // Legal q r b} * 2^Nat.card J ≤ F.deficit D := by
  classical
  dsimp only
  let C := PairOrbits.Points p h
  let J := {z : F.CoreState D // z∉PairOrbits.Points p h}
  let q : Equiv.Perm C := (p^s).subtypePerm (fun z=>PairOrbits.points_shift_iff p h z s)
  let r : Equiv.Perm C := (p^t).subtypePerm (fun z=>PairOrbits.points_shift_iff p h z t)
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  have heavy (b : C→Bool) (L : Legal q r b) :
      1 < (occupied (fun z => !(b z))).card := by
    let A := {z : C // b z=true}
    let B := {z : C // b z=false}
    have Bdef (z : C) : b z≠true ↔ b z=false := by cases b z <;> simp
    have K : Nat.card A + Nat.card B = Nat.card C := by
      have S := Nat.card_congr (Equiv.sumCompl (fun z : C=>b z=true))
      have T : Nat.card {z : C // b z≠true} = Nat.card B :=
        Nat.card_congr (Equiv.subtypeEquivRight Bdef)
      rwa [Nat.card_sum,T] at S
    let f (z : A) : Bool × B :=
      if E : b (q z.val)=false then (false,⟨q z.val,E⟩) else
        (true,⟨r z.val,by
          have N : b (q z.val)=true := by cases H:b (q z.val) <;> simp_all
          have U := L z.val z.prop
          rw [N] at U
          cases H:b (r z.val) <;> simp_all⟩)
    have fi : Function.Injective f := by
      intro x y E
      apply Subtype.ext
      by_cases H : b (q x.val)=false <;> by_cases K : b (q y.val)=false
      · have J := congrArg (fun z : Bool × B=>z.2.val) E
        apply q.injective
        simpa [f,H,K] using J
      · simp [f,H,K] at E
      · simp [f,H,K] at E
      · have J := congrArg (fun z : Bool × B=>z.2.val) E
        apply r.injective
        simpa [f,H,K] using J
    have bb := Nat.card_le_card_of_injective f fi
    rw [Nat.card_prod] at bb
    have two : 2≤Nat.card B := by
      change 4≤Nat.card C at hl
      have Z : Nat.card Bool =2 := by simp
      rw [Z] at bb
      omega
    let e : B ≃ ↥(occupied (fun z : C => !(b z))) :=
      Equiv.subtypeEquivRight (fun z=>by rw [mem_occupied]; cases b z <;> simp)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at two
    omega
  let Z := {b : C→Bool // Legal q r b} × (J→Bool)
  let mask (V : Z) : Mask (F.CoreState D) :=
    fun z=>if hz : z∈C then !(V.1.val ⟨z,hz⟩) else V.2 ⟨z,hz⟩
  have long (V : Z) (z : C) : mask V z.val= !(V.1.val z) := by simp [mask,z.prop]
  have outside (V : Z) (z : J) : mask V z.val=V.2 z := by
    have N : z.val∉C := z.prop
    simp [mask,N]
  have miss (V : Z) : ¬ F.CoreHit D (mask V) := by
    intro hit
    have H := heavy V.1.val V.1.prop
    let g (z : ↥(occupied (fun z : C=> !(V.1.val z)))) : ↥(occupied (mask V)) :=
      ⟨z.val.val,mem_occupied.mpr (by
        rw [long]
        exact (@mem_occupied C _ _ (fun z=> !(V.1.val z)) z.val).mp z.prop)⟩
    have gi : Function.Injective g := by
      intro x y E
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : ↥(occupied (mask V))=>z.val) E
    have hc := Nat.card_le_card_of_injective g gi
    simp only [Nat.card_eq_fintype_card,Fintype.card_coe] at hc
    obtain ⟨Y,j,hf,hz,E⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit (H.trans_le hc)
    obtain ⟨A,B⟩ := ordinary_gate_exit_and_merge D F a p (h:=h) (by simp [he]) hm j Y.val hf hz E
    let u : C := ⟨(p^(-(j : ℤ))) h,⟨-(j : ℤ),rfl⟩⟩
    have Qe : (q u).val=(p^(-(j : ℤ))) ((p^s) h) := Equiv.Perm.zpow_apply_comm _ _ _
    have Re : (r u).val=(p^(-(j : ℤ))) ((p^t) h) := Equiv.Perm.zpow_apply_comm _ _ _
    change mask V u.val=false at A
    rw [long] at A
    have H1 : V.1.val u=true := by cases H:V.1.val u <;> simp_all
    rw [←Qe,←Re,long,long] at B
    exact V.1.prop u H1 (Bool.not_inj B)
  let enc (V : Z) : F.Missing D := ⟨mask V,miss V⟩
  have ei : Function.Injective enc := by
    intro V W E
    have T : mask V=mask W := congrArg Subtype.val E
    apply Prod.ext
    · apply Subtype.ext
      funext z
      have B := congrFun T z.val
      rw [long,long] at B
      exact Bool.not_inj B
    · funext z
      have B := congrFun T z.val
      rwa [outside,outside] at B
  have h := Nat.card_le_card_of_injective enc ei
  have Zb : Nat.card Bool =2 := by simp
  rw [Nat.card_prod,Nat.card_fun,Zb] at h
  exact h

#print axioms legal_flip
#print axioms flip_cube
#print axioms internal_shadow_bound
end ReversalFormal.InternalMergeEntropy
