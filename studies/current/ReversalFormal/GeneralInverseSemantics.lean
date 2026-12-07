import ReversalFormal.UniversalDeficit

namespace ReversalFormal

/-- No accessibility assumption is necessary if one only compares a mask's
values on the accessible part of the source DFA. -/
theorem observed_eq_iff_accessible_part (D : DFA Q) (X Y : Mask Q) :
    observed D X=observed D Y ↔ ∀ q, (∃ u : Word, run D D.start u=q) → X q=Y q := by
  constructor
  · intro E q H
    obtain ⟨u,U⟩ := H
    have J := congrFun E u.reverse
    simpa [observed,U] using J
  · intro E
    funext w
    exact E _ ⟨w.reverse,rfl⟩

abbrev AccessPart (D : DFA Q) := {q : Q // ∃ w : Word, run D D.start w=q}

def accessiblePart (D : DFA Q) : DFA (AccessPart D) where
  start := ⟨D.start,⟨[],rfl⟩⟩
  step q a := ⟨D.step q.val a,by
    obtain ⟨w,W⟩ := q.prop
    exact ⟨w++[a],by rw [run_append,W]; rfl⟩⟩
  final q := D.final q.val

theorem accessiblePart_run (D : DFA Q) (q : AccessPart D) (w : Word) :
    (run (accessiblePart D) q w).val=run D q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih ((accessiblePart D).step q a)

theorem accessiblePart_accessible (D : DFA Q) : accessible (accessiblePart D) := by
  intro q
  obtain ⟨w,W⟩ := q.prop
  exact ⟨w,Subtype.ext ((accessiblePart_run D _ w).trans W)⟩

theorem accessiblePart_language (D : DFA Q) : accepts (accessiblePart D)=accepts D := by
  funext w
  exact congrArg D.final (accessiblePart_run D _ w)

theorem play_accessiblePart (D : DFA Q) (X : Mask Q) (w : Word) (q : AccessPart D) :
    play (accessiblePart D) (fun p => X p.val) w q=play D X w q.val := by
  rw [play_spec,play_spec,accessiblePart_run]

theorem reverse_general_upper {Q : Type} (D : DFA Q) [Finite Q] :
    Nat.card (Residuals (reverseLang (accepts D)))≤2^(Nat.card (AccessPart D)) := by
  classical
  rw [←accessiblePart_language D]
  let E := reversedEquiv (accessiblePart D) (accessiblePart_accessible D)
  have K := Nat.card_congr (show Reached (accessiblePart D) ≃ _ from
    ⟨E.toFun,E.invFun,E.left_inv,E.right_inv⟩)
  have b := Nat.card_le_card_of_injective (Subtype.val : Reached (accessiblePart D) → Mask (AccessPart D))
    Subtype.val_injective
  rw [K,Nat.card_fun] at b
  simpa [Nat.card_eq_fintype_card (α:=Bool)] using b

/-- Specialize the generic finite-state loop-deletion lemma to our real
transition semantics; no bound on the final language is assumed. -/
theorem shortest_run_bound (D : DFA Q) [Fintype Q] (s t : Q)
    (H : ∃ w : Word, run D s w=t) :
    ∃ w : Word, run D s w=t ∧ w.length<Fintype.card Q := by
  classical
  let S (n : Nat) : Prop := ∃ w : Word, run D s w=t ∧ w.length=n
  have ex : ∃ n, S n := by
    obtain ⟨w,E⟩ := H
    exact ⟨w.length,w,E,rfl⟩
  obtain ⟨w,W,L⟩ := Nat.find_spec ex
  refine ⟨w,W,?_⟩
  by_contra! len
  let f (k : Fin (Fintype.card Q+1)) := run D s (w.take k.val)
  have pair : ∃ i j, i≠j ∧ f i=f j := by
    by_contra! H
    have I : Function.Injective f := fun i j eq => by by_contra N; exact H i j N eq
    have V := Fintype.card_le_of_injective f I
    simp at V
  obtain ⟨i,j,ne,E⟩ := pair
  have order : ∃ a b : Fin (Fintype.card Q+1), a.val<b.val ∧
      run D s (w.take a.val)=run D s (w.take b.val) := by
    have nval : i.val≠j.val := fun H => ne (Fin.ext H)
    by_cases H : i.val<j.val
    · exact ⟨i,j,H,E⟩
    · exact ⟨j,i,by omega,E.symm⟩
  obtain ⟨a,b,ab,K⟩ := order
  have bb : b.val≤w.length := by have := b.isLt; omega
  let v := w.take a.val ++ w.drop b.val
  have shorter : v.length<w.length := by
    simp only [v,List.length_append,List.length_take,List.length_drop]
    omega
  have reach : run D s v=t := by
    dsimp [v]
    rw [run_append,K,←run_append,List.take_append_drop,W]
  exact (Nat.not_lt_of_ge (Nat.find_min' ex (show S v.length from ⟨_,reach,rfl⟩))) (L ▸ shorter)

def inverseDFA (D : DFA Q) : DFA (Mask Q) :=
  ⟨D.final,fun X a => pre D a X,fun X => X D.start⟩

theorem inverseDFA_run (D : DFA Q) (X : Mask Q) (w : Word) :
    run (inverseDFA D) X w=play D X w := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih => exact ih _

theorem reverse_short_word (D : DFA Q) [Fintype Q] (T : Mask Q)
    (H : ∃ w : Word, play D D.final w=T) :
    ∃ w : Word, play D D.final w=T ∧ w.length<2^(Fintype.card Q) := by
  classical
  obtain ⟨w,E,L⟩ := shortest_run_bound (inverseDFA D) D.final T
    (by simpa [inverseDFA_run] using H)
  refine ⟨w,by rwa [inverseDFA_run] at E,?_⟩
  simpa [Fintype.card_fun] using L


def reachedInverseDFA (D : DFA Q) : DFA (Reached D) where
  start := ⟨D.final,⟨[],rfl⟩⟩
  step X b := ⟨pre D b X.val,by
    obtain ⟨w,W⟩ := X.prop
    exact ⟨w++[b],by rw [play_append,W]; rfl⟩⟩
  final X := X.val D.start

theorem reachedInverse_run (D : DFA Q) (X : Reached D) (w : Word) :
    (run (reachedInverseDFA D) X w).val=play D X.val w := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih => exact ih ((reachedInverseDFA D).step X a)

theorem reachedInverse_accessible (D : DFA Q) : accessible (reachedInverseDFA D) := by
  intro X
  obtain ⟨w,W⟩ := X.prop
  exact ⟨w,Subtype.ext ((reachedInverse_run D _ w).trans W)⟩

theorem reachedInverse_lang (D : DFA Q) : accepts (reachedInverseDFA D)=reverseLang (accepts D) := by
  funext w
  unfold accepts
  change (run (reachedInverseDFA D) (reachedInverseDFA D).start w).val D.start=_
  rw [reachedInverse_run,play_spec]
  rfl

theorem accessiblePart_card {Q : Type} (D : DFA Q) (A : accessible D) :
    Nat.card (AccessPart D)=Nat.card Q :=
  Nat.card_congr ⟨Subtype.val,fun q => ⟨q,A q⟩,fun _=>rfl,fun _=>rfl⟩

/-- A symmetric numerical constraint on the full reversal spectrum of
general binary regular languages, for any finite accessible separating
source. Prefix-freeness is not required. -/
theorem binary_reversal_two_sided {Q : Type} [Finite Q] (D : DFA Q)
    (A : accessible D) (S : separation D) :
    let n := Nat.card Q
    let r := Nat.card (Residuals (reverseLang (accepts D)))
    r≤2^n ∧ n≤2^r := by
  dsimp only
  have U := reverse_general_upper D
  rw [accessiblePart_card D A] at U
  refine ⟨U,?_⟩
  let R := reachedInverseDFA D
  have L := reverse_general_upper R
  rw [accessiblePart_card R (reachedInverse_accessible D),show accepts R=reverseLang (accepts D) from reachedInverse_lang D,
    show reverseLang (reverseLang (accepts D))=accepts D from funext (fun w => by simp [reverseLang])] at L
  let e := reversedEquiv D A
  let f := originalEquiv D A S
  have E : Nat.card (Reached D)=Nat.card (Residuals (reverseLang (accepts D))) :=
    Nat.card_congr ⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩
  have F : Nat.card Q=Nat.card (Residuals (accepts D)) :=
    Nat.card_congr ⟨f.toFun,f.invFun,f.left_inv,f.right_inv⟩
  exact F.trans_le (E ▸ L)

end ReversalFormal
