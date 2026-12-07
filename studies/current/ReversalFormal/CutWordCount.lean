import ReversalFormal.PairedRotor
import Mathlib.Data.Fintype.Sigma

namespace ReversalFormal.AlphabetReversal

abbrev SignWord (g : Nat) (M : Type*) := Fin (g+1) → Bool ⊕ M

def CutWord (w : SignWord g M) : Prop :=
  ∃ (t : Nat) (s : Bool), t≤g+1 ∧
    ∀ i b, w i=Sum.inl b → b=cutoffPhase t s i

def noSigns (w : SignWord g M) : Prop := ∀ i b, w i≠Sum.inl b

def Pinned (w : SignWord g M) (i : Fin (g+1)) (s : Bool) : Prop :=
  w i=.inl s ∧ ∀ j b, w j=.inl b → b=cutoffPhase i.val (!s) j

theorem pinned_cut {w : SignWord g M} (i : Fin (g+1)) (s : Bool) (H : Pinned w i s) :
    CutWord w := ⟨i.val,!s,by omega,H.2⟩

theorem noSigns_cut {w : SignWord g M} (H : noSigns w) : CutWord w :=
  ⟨0,false,by omega,fun i b K => (H i b K).elim⟩

theorem pinned_unique {w : SignWord g M} {i j : Fin (g+1)} {s z : Bool}
    (H : Pinned w i s) (K : Pinned w j z) : i=j ∧ s=z := by
  have A := H.2 j z K.1
  have B := K.2 i s H.1
  have E : i.val=j.val := by
    by_contra N
    by_cases L : i.val < j.val
    · have K' : ¬ (j.val < i.val) := by omega
      simp only [cutoffPhase,if_neg K',if_pos L,Bool.not_not] at A B
      rw [A] at B
      cases s <;> contradiction
    · have K' : j.val < i.val := by omega
      simp only [cutoffPhase,if_neg L,if_pos K',Bool.not_not] at A B
      rw [←B] at A
      cases s <;> contradiction
  exact ⟨Fin.ext E,Sum.inl.inj (H.1.symm.trans (Fin.ext E ▸ K.1))⟩

theorem cut_pinned_or_neutral {w : SignWord g M} (H : CutWord w) :
    noSigns w ∨ ∃ (i : Fin (g+1)) (s : Bool), Pinned w i s := by
  classical
  obtain ⟨t,s,_,C⟩ := H
  by_cases A : ∃ i : Fin (g+1), t ≤ i.val ∧ w i=.inl (!s)
  · right
    let P (n : Nat) : Prop :=
      ∃ j : Fin (g+1), j.val=n ∧ t ≤ j.val ∧ w j=.inl (!s)
    have ep : ∃ n, P n := by obtain ⟨i,I,W⟩ := A; exact ⟨i.val,i,rfl,I,W⟩
    obtain ⟨i,I,J,W⟩ := Nat.find_spec ep
    refine ⟨i,!s,W,fun j b Z => ?_⟩
    have E := C j b Z
    by_cases K : j.val < i.val
    · have L : j.val < t := by
        by_contra! L
        have bE : b= !s := by simpa [cutoffPhase,show ¬ (j.val < t) by omega] using E
        exact (Nat.not_lt_of_ge (Nat.find_min' ep ⟨j,rfl,L,bE ▸ Z⟩)) (by omega)
      simpa only [cutoffPhase,if_pos K,if_pos L,Bool.not_not] using E
    · have L : ¬ (j.val < t) := by omega
      simpa only [cutoffPhase,if_neg K,if_neg L,Bool.not_not] using E
  · by_cases N : ∃ i b, w i=.inl b
    · right
      have all (j : Fin (g+1)) (b : Bool) (B : w j=.inl b) : b=s := by
        have E := C j b B
        by_cases L : j.val < t
        · simpa [cutoffPhase,L] using E
        · have K : b= !s := by simpa [cutoffPhase,L] using E
          exact (A ⟨j,by omega,K ▸ B⟩).elim
      let P (n : Nat) : Prop := ∃ j : Fin (g+1), j.val=n ∧ w j=.inl s
      have ep : ∃ n, P n := by
        obtain ⟨i,b,B⟩ := N
        exact ⟨i.val,i,rfl,(all i b B) ▸ B⟩
      obtain ⟨i,I,W⟩ := Nat.find_spec ep
      refine ⟨i,s,W,fun j b B => ?_⟩
      have E := all j b B
      have L : ¬ (j.val < i.val) := fun K =>
        (Nat.not_lt_of_ge (Nat.find_min' ep ⟨j,rfl,E ▸ B⟩)) (by omega)
      simpa [cutoffPhase,L] using E
    · exact Or.inl (fun i b H => N ⟨i,b,H⟩)

noncomputable def neutralEquiv (g : Nat) (M : Type*) :
    (Fin (g+1) → M) ≃ {w : SignWord g M // noSigns w} := by
  let f (X : Fin (g+1) → M) : {w : SignWord g M // noSigns w} :=
    ⟨fun i => .inr (X i),fun _ _ E => nomatch E⟩
  have I : Function.Injective f := by
    intro X Y E
    funext i
    exact Sum.inr.inj (congrFun (congrArg Subtype.val E) i)
  have S : Function.Surjective f := by
    intro W
    have E (i : Fin (g+1)) : ∃ x, W.val i=.inr x := by
      cases K : W.val i with
      | inl b => exact (W.prop i b K).elim
      | inr x => exact ⟨x,rfl⟩
    exact ⟨fun i => Classical.choose (E i),Subtype.ext (funext (fun i =>
      (Classical.choose_spec (E i)).symm))⟩
  exact Equiv.ofBijective f ⟨I,S⟩

noncomputable def pinnedEquiv (i : Fin (g+1)) (s : Bool) (M : Type*) :
    ({j : Fin (g+1) // j≠i} → Option M) ≃ {w : SignWord g M // Pinned w i s} := by
  classical
  let out (j : Fin (g+1)) : Option M → Bool ⊕ M
    | none => .inl (cutoffPhase i.val (!s) j)
    | some t => .inr t
  have oi (j) : Function.Injective (out j) := by rintro (_|a) (_|b) E <;> cases E <;> rfl
  let f (x : {j : Fin (g+1) // j≠i} → Option M) (j : Fin (g+1)) : Bool ⊕ M :=
    if H : j=i then .inl s else out j (x ⟨j,H⟩)
  have pin (x) : Pinned (f x) i s := by
    refine ⟨by simp [f],fun j b W => ?_⟩
    by_cases H : j=i
    · subst j
      simp [f,cutoffPhase] at W ⊢
      exact W.symm
    · change (if h : j=i then Sum.inl s else out j (x ⟨j,h⟩))=Sum.inl b at W
      rw [dif_neg H] at W
      cases K : x ⟨j,H⟩ with
      | none =>
        have F : (Sum.inl (cutoffPhase i.val (!s) j) : Bool ⊕ M)=Sum.inl b := by
          simpa only [K,out] using W
        exact (Sum.inl.inj F).symm
      | some a => simp [K,out] at W
  refine Equiv.ofBijective (fun x => ⟨f x,pin x⟩) ⟨?_,?_⟩
  · intro x y E
    funext j
    apply oi j.val
    have H := congrFun (congrArg Subtype.val E) j.val
    simpa [f,j.prop] using H
  · intro w
    have e (j : {j : Fin (g+1) // j≠i}) : ∃ x, out j.val x=w.val j.val := by
      cases W : w.val j.val with
      | inl b => exact ⟨none,congrArg Sum.inl ((w.prop.2 _ _ W).symm)⟩
      | inr m => exact ⟨some m,rfl⟩
    refine ⟨fun j => Classical.choose (e j),Subtype.ext (funext (fun j => ?_))⟩
    by_cases H : j=i
    · subst j
      simpa [f] using w.prop.1.symm
    · simpa [f,H] using Classical.choose_spec (e ⟨j,H⟩)

noncomputable def cutWordDecomposition (g : Nat) (M : Type*) :
    {w : SignWord g M // noSigns w} ⊕
      (Σ p : Fin (g+1) × Bool, {w : SignWord g M // Pinned w p.1 p.2}) ≃
      {w : SignWord g M // CutWord w} := by
  let f : ({w : SignWord g M // noSigns w} ⊕
      (Σ p : Fin (g+1) × Bool, {w : SignWord g M // Pinned w p.1 p.2})) →
      {w : SignWord g M // CutWord w}
    | .inl w => ⟨w.val,noSigns_cut w.prop⟩
    | .inr ⟨p,w⟩ => ⟨w.val,pinned_cut p.1 p.2 w.prop⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro (X|⟨⟨i,s⟩,X⟩) (Y|⟨⟨j,z⟩,Y⟩) E
    all_goals have K : X.val=Y.val := congrArg (fun z : {w : SignWord g M // CutWord w} => z.val) E
    · exact congrArg Sum.inl (Subtype.ext K)
    · exact (X.prop j z (K.symm ▸ Y.prop.1)).elim
    · exact (Y.prop i s (K ▸ X.prop.1)).elim
    · have H := pinned_unique X.prop (K.symm ▸ Y.prop)
      obtain ⟨rfl,rfl⟩ := H
      have E : X=Y := Subtype.ext K
      cases E
      rfl
  · intro w
    rcases cut_pinned_or_neutral w.prop with h|⟨i,s,h⟩
    · exact ⟨.inl ⟨w.val,h⟩,rfl⟩
    · exact ⟨.inr ⟨(i,s),⟨w.val,h⟩⟩,rfl⟩

private theorem omit_index_card (i : Fin (g+1)) :
    Nat.card {j : Fin (g+1) // j≠i}=g := by
  classical
  have K := Nat.card_congr (Equiv.sumCompl (fun j : Fin (g+1) => j=i))
  rw [Nat.card_sum,Nat.card_fin] at K
  have L : Nat.card {j : Fin (g+1) // j=i}=1 :=
    Nat.card_unique
  rw [L] at K
  change 1+Nat.card {j : Fin (g+1) // j≠i}=g+1 at K
  omega

theorem cut_word_count (g : Nat) (M : Type) [Fintype M] :
    Nat.card {w : SignWord g M // CutWord w}=
      (Nat.card M)^(g+1)+2*(g+1)*(Nat.card M+1)^g := by
  classical
  letI : Fintype {w : SignWord g M // noSigns w} := inferInstanceAs
    (Fintype {w : Fin (g+1) → Bool ⊕ M // noSigns w})
  letI (p : Fin (g+1) × Bool) : Fintype {w : SignWord g M // Pinned w p.1 p.2} :=
    inferInstanceAs (Fintype {w : Fin (g+1) → Bool ⊕ M // Pinned w p.1 p.2})
  rw [←Nat.card_congr (cutWordDecomposition g M),Nat.card_sum,Nat.card_sigma,
    ←Nat.card_congr (neutralEquiv g M),Nat.card_fun,Nat.card_fin]
  have H (p : Fin (g+1) × Bool) :
      Nat.card {w : SignWord g M // Pinned w p.1 p.2}=(Nat.card M+1)^g := by
    rw [←Nat.card_congr (pinnedEquiv p.1 p.2 M),Nat.card_fun,omit_index_card,
      Nat.card_eq_fintype_card (α:=Option M),Fintype.card_option,Nat.card_eq_fintype_card (α:=M)]
  simp_rw [H]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  simp only [Nat.cast_id]
  ac_rfl

end ReversalFormal.AlphabetReversal
