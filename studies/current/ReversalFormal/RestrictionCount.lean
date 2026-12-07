import ReversalFormal.UniversalRestrictiveLetters

namespace ReversalFormal
namespace Restriction

variable {A : Type u} [DecidableEq A]

def support : Restriction A → Finset A
  | .zeroAt x => {x}
  | .equalAt x y _ => {x,y}

theorem support_nonempty (C : Restriction A) : C.support.Nonempty := by
  cases C with
  | zeroAt x => exact ⟨x,by simp [support]⟩
  | equalAt x y h => exact ⟨x,by simp [support]⟩

theorem allows_congr (C : Restriction A) (X Y : Mask A)
    (h : ∀ i ∈ C.support, X i = Y i) : C.Allows X ↔ C.Allows Y := by
  cases C with
  | zeroAt x =>
    have hx := h x (by simp [support])
    simp [Allows,hx]
  | equalAt x y ne =>
    have hx := h x (by simp [support])
    have hy := h y (by simp [support])
    simp [Allows,hx,hy]

theorem same_support (C D : Restriction A) (e : C.support=D.support) (X : Mask A) :
    C.Allows X ↔ D.Allows X := by
  cases C with
  | zeroAt a =>
    cases D with
    | zeroAt b =>
      have h : a=b := by simpa [support] using e
      subst b
      rfl
    | equalAt b c h =>
      have hb : b=a := by
        have hb : b ∈ (Restriction.equalAt b c h).support := by simp [support]
        rw [←e] at hb
        simpa [support] using hb
      have hc : c=a := by
        have hc : c ∈ (Restriction.equalAt b c h).support := by simp [support]
        rw [←e] at hc
        simpa [support] using hc
      exact (h (hb.trans hc.symm)).elim
  | equalAt a b h =>
    cases D with
    | zeroAt c =>
      have ha : a=c := by
        have ha : a ∈ (Restriction.equalAt a b h).support := by simp [support]
        rw [e] at ha
        simpa [support] using ha
      have hb : b=c := by
        have hb : b ∈ (Restriction.equalAt a b h).support := by simp [support]
        rw [e] at hb
        simpa [support] using hb
      exact (h (ha.trans hb.symm)).elim
    | equalAt c d g =>
      have ea : a=c ∨ a=d := by
        have ea : a ∈ (Restriction.equalAt a b h).support := by simp [support]
        rw [e] at ea
        simpa [support] using ea
      have eb : b=c ∨ b=d := by
        have eb : b ∈ (Restriction.equalAt a b h).support := by simp [support]
        rw [e] at eb
        simpa [support] using eb
      rcases ea with rfl|rfl <;> rcases eb with rfl|rfl <;>
        first | exact (h rfl).elim | simp [Allows,eq_comm]

def force (C : Restriction A) (i : A) (X : Mask A) : Mask A :=
  Function.update X i (match C with
    | .zeroAt _ => true
    | .equalAt a b _ => !(X (if i=a then b else a)))

theorem force_other (C : Restriction A) (X : Mask A) {i j : A} (h : j ≠ i) :
    C.force i X j = X j := by simp [force,Function.update_of_ne h]

theorem force_violates (C : Restriction A) (X : Mask A) {i : A} (h : i ∈ C.support) :
    ¬ C.Allows (C.force i X) := by
  cases C with
  | zeroAt a =>
    have e : i=a := by simpa [support] using h
    subst i
    simp [Allows,force]
  | equalAt a b ne =>
    have e : i=a ∨ i=b := by simpa [support] using h
    rcases e with rfl|rfl
    · cases hx : X b <;> simp [Allows,force,Function.update_of_ne ne.symm,hx]
    · cases hx : X a <;> simp [Allows,force,Function.update_of_ne ne,hx,ne.symm]

def ViolatesBoth (C D : Restriction A) :=
  { X : Mask A // ¬ C.Allows X ∧ ¬ D.Allows X }

noncomputable instance (C D : Restriction A) [Fintype A] : Fintype (ViolatesBoth C D) := by
  classical
  unfold ViolatesBoth
  infer_instance

theorem capacity_same (C D : Restriction A) [Fintype A] (e : C.support=D.support) :
    Nat.card (Mask A) ≤ Nat.card (ViolatesBoth C D) * 2 := by
  classical
  obtain ⟨i,hi⟩ := C.support_nonempty
  let f (X : Mask A) : ViolatesBoth C D × Bool :=
    ⟨⟨C.force i X, C.force_violates X hi,
      fun h => C.force_violates X hi ((C.same_support D e _).2 h)⟩,X i⟩
  have hinj : Function.Injective f := by
    intro X Y e
    have ei : X i=Y i := congrArg Prod.snd e
    have ef : C.force i X = C.force i Y :=
      congrArg (fun p : ViolatesBoth C D × Bool => p.1.val) e
    funext j
    by_cases h : j=i
    · simpa [h] using ei
    · simpa only [C.force_other X h,C.force_other Y h] using congrFun ef j
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod] at h
  simpa using h

theorem capacity_outside (C D : Restriction A) [Fintype A] {i : A}
    (hi : i ∈ C.support) (ho : i ∉ D.support) :
    Nat.card (Mask A) ≤ Nat.card (ViolatesBoth C D) * 4 := by
  classical
  obtain ⟨j,hj⟩ := D.support_nonempty
  have ne : i≠j := fun e => ho (e.symm ▸ hj)
  let f (X : Mask A) : ViolatesBoth C D × (Bool × Bool) :=
    ⟨⟨C.force i (D.force j X), C.force_violates _ hi, by
      intro ha
      apply D.force_violates X hj
      apply (D.allows_congr _ _ ?_).mp ha
      intro x hx
      exact C.force_other _ (fun e => ho (e ▸ hx))⟩,X i,X j⟩
  have hinj : Function.Injective f := by
    intro X Y e
    have ei : X i=Y i := congrArg (fun z => z.2.1) e
    have ej : X j=Y j := congrArg (fun z => z.2.2) e
    have ef : C.force i (D.force j X) = C.force i (D.force j Y) :=
      congrArg (fun p : ViolatesBoth C D × (Bool × Bool) => p.1.val) e
    funext x
    by_cases h : x=i
    · simpa [h] using ei
    by_cases h' : x=j
    · simpa [h'] using ej
    simpa only [C.force_other _ h,D.force_other _ h'] using congrFun ef x
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod,Nat.card_prod] at h
  simpa using h

theorem both_capacity (C D : Restriction A) [Fintype A] :
    Nat.card (Mask A) ≤ Nat.card (ViolatesBoth C D) * 4 := by
  classical
  by_cases e : C.support=D.support
  · have h := capacity_same C D e
    omega
  by_cases hh : ∃ i ∈ C.support, i ∉ D.support
  · obtain ⟨i,hi,hout⟩ := hh
    exact capacity_outside C D hi hout
  have h' : ∃ i ∈ D.support, i ∉ C.support := by
    by_contra h'
    push Not at hh h'
    exact e (Finset.Subset.antisymm hh h')
  obtain ⟨i,hi,hout⟩ := h'
  have H := capacity_outside D C hi hout
  let eqv : ViolatesBoth D C ≃ ViolatesBoth C D :=
    ⟨fun z => ⟨z.val,z.prop.2,z.prop.1⟩,
     fun z => ⟨z.val,z.prop.2,z.prop.1⟩,
     fun _ => rfl,fun _ => rfl⟩
  rwa [Nat.card_congr eqv] at H

theorem both_count (C D : Restriction A) [Fintype A] (ha : 2 ≤ Nat.card A) :
    2 ^ (Nat.card A-2) ≤ Nat.card (ViolatesBoth C D) := by
  have H := both_capacity C D
  rw [Nat.card_fun] at H
  have e : Nat.card Bool = 2 := by simp
  rw [e,←Nat.sub_add_cancel ha,pow_add] at H
  change 2 ^ (Nat.card A-2) * 4 ≤ Nat.card (ViolatesBoth C D) * 4 at H
  omega

end Restriction
end ReversalFormal
