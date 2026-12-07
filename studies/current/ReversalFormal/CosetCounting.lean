import ReversalFormal.RareStepComplete
import Mathlib.GroupTheory.Index

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

def GroupCuts {A : Type u} [Add A] (s t : A) :=
  {H : Finset A // ∀ x∈H, x+s∈H ↔ x+t∉H}

section Cosets
variable {A : Type u} [AddCommGroup A] (H : AddSubgroup A)

abbrev qMap : A →+ A ⧸ H := QuotientAddGroup.mk' H

noncomputable def rep (c : A ⧸ H) : A :=
  Classical.choose (QuotientAddGroup.mk'_surjective H c)

@[simp] theorem qRep (c : A ⧸ H) : qMap H (rep H c)=c :=
  Classical.choose_spec (QuotientAddGroup.mk'_surjective H c)

noncomputable def offset (x : A) : H := ⟨x-rep H (qMap H x),by
  apply (QuotientAddGroup.eq_zero_iff (N:=H) _).1
  change qMap H (x-rep H (qMap H x))=0
  rw [map_sub,qRep,sub_self]⟩

@[simp] theorem qEmbed (c : A ⧸ H) (z : H) : qMap H (rep H c+z.val)=c := by
  rw [map_add,qRep]
  have qz : qMap H z.val=0 := (QuotientAddGroup.eq_zero_iff (N:=H) _).2 z.prop
  rw [qz,add_zero]

@[simp] theorem rep_offset (x : A) : rep H (qMap H x)+(offset H x).val=x := by
  change rep H (qMap H x)+(x-rep H (qMap H x))=x
  rw [add_comm,sub_add_cancel]

@[simp] theorem offset_embed (c : A ⧸ H) (z : H) : offset H (rep H c+z.val)=z := by
  apply Subtype.ext
  change rep H c+z.val - rep H (qMap H (rep H c+z.val))=z.val
  rw [qEmbed,add_comm,add_sub_cancel_right]

@[simp] theorem q_add_offset (x : A) (s : H) : qMap H (x+s.val)=qMap H x := by
  rw [map_add]
  have E : qMap H s.val=0 := (QuotientAddGroup.eq_zero_iff (N:=H) _).2 s.prop
  rw [E,add_zero]

@[simp] theorem offset_add (x : A) (s : H) : offset H (x+s.val)=offset H x+s := by
  apply Subtype.ext
  change x+s.val-rep H (qMap H (x+s.val))=x-rep H (qMap H x)+s.val
  rw [q_add_offset]
  rw [add_comm x s.val,add_sub_assoc,add_comm]

variable [Fintype A]

/-- The two generators preserve each coset. Reading or assembling the
valid set coset by coset gives a genuine equivalence. -/
noncomputable def coset_cuts_equiv (s t : H) :
    ((A ⧸ H) → GroupCuts s t) ≃ GroupCuts s.val t.val := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  let toFull (Y : (A ⧸ H) → GroupCuts s t) : GroupCuts s.val t.val := by
    refine ⟨Finset.univ.filter (fun x => offset H x ∈ (Y (qMap H x)).val),?_⟩
    intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,q_add_offset,offset_add] at hx ⊢
    exact (Y (qMap H x)).prop _ hx
  let toFamily (X : GroupCuts s.val t.val) (c : A ⧸ H) : GroupCuts s t := by
    refine ⟨Finset.univ.filter (fun a : H => rep H c+a.val∈X.val),?_⟩
    intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,AddSubgroup.coe_add] at hx ⊢
    simpa only [add_assoc] using X.prop (rep H c+x.val) hx
  refine ⟨toFull,toFamily,?_,?_⟩
  · intro Y
    funext c
    apply Subtype.ext
    ext z
    change z ∈ Finset.univ.filter (fun a : H => rep H c+a.val∈(toFull Y).val) ↔ _
    simp only [toFull,Finset.mem_filter,Finset.mem_univ,true_and,qEmbed,offset_embed]
  · intro X
    apply Subtype.ext
    ext z
    change z ∈ Finset.univ.filter (fun x => offset H x∈(toFamily X (qMap H x)).val) ↔ _
    simp only [toFamily,Finset.mem_filter,Finset.mem_univ,true_and,rep_offset]

theorem coset_cuts_card (s t : H) :
    Nat.card (GroupCuts s.val t.val) = Nat.card (GroupCuts s t) ^ Nat.card (A ⧸ H) := by
  rw [←Nat.card_congr (coset_cuts_equiv H s t),Nat.card_fun]

end Cosets

theorem circular_coset_power {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m)) (s t : H) :
    Nat.card (CircularCuts s.val t.val) =
      Nat.card (GroupCuts s t) ^ Nat.card (ZMod m ⧸ H) :=
  coset_cuts_card H s t

end ReversalFormal.ShortestCircular
