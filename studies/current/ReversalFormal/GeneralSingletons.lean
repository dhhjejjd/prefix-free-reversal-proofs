import ReversalFormal.GeneralGates
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (single pair pp bb turn turn_inj turn_add turn_start turn_to_zero)

abbrev Hit (P : Spec l d) (m : Nat) (X : Mask (Pos l d m)) :=
  ∃ w, play (machine P m) (machine P m).final w = X

theorem Hit.more {P : Spec l d} {X : Mask (Pos l d m)} (hx : Hit P m X) (v : Word) :
    Hit P m (play (machine P m) X v) := by
  obtain ⟨w, hw⟩ := hx
  exact ⟨w++v, by rw [play_append,hw]⟩

def back (P : Spec l d) (X : Mask (Pos l d m)) :
    Mask (Pos l d m) := fun x => X (gate P x)

theorem Hit.b {P : Spec l d} {X : Mask (Pos l d m)} (hx : Hit P m X) :
    Hit P m (back P X) := hx.more bb

theorem finish_hit (P : Spec l d) (m : Nat) : Hit P m (single .finish) := by
  refine ⟨[], ?_⟩
  funext x
  cases x <;> rfl

theorem long_zero_hit (P : Spec l d) (m : Nat) : Hit P m (single (.long 0)) := by
  have h := (finish_hit P m).b
  convert h using 1
  funext x
  cases x with
  | long i => by_cases h : i=0 <;> by_cases e : i=P.pivot <;> simp [back,gate,single,h,e]
  | short i =>
    by_cases h : i=0 ∨ i=turn 0 (q l d)
    · simp [back,gate,single,h]
    · by_cases e : i=turn 0 (offset l d)
      · subst i
        by_cases hm : 0<m <;> simp [back,gate,single,h,chainHead,hm]
      · simp [back,gate,single,h,e]
  | chain i => by_cases hi : i.val+1<m <;> simp [back,gate,nextChain,single,hi]
  | finish | dead => rfl

theorem singleton_turn (P : Spec l d) (x : Pos l d m) (hx : Core x) (k : Nat) :
    play (machine P m) (single (coreTurn k x)) (pp k) = single x := by
  have inj : Function.Injective (coreTurn (l:=l) (d:=d) (m:=m) k) := by
    intro a b h
    cases a <;> cases b <;> simp_all [coreTurn] <;> exact turn_inj k h
  funext a
  rw [play_spec,List.reverse_replicate]
  by_cases ha : Core a
  · rw [run_spin P a ha k]
    simp [single,inj.eq_iff]
  · have h : a = .finish ∨ a = .dead := by classical exact not_and_or.mp ha |>.imp not_not.mp not_not.mp
    rcases h with rfl|rfl
    · cases k with
      | zero => cases x <;> rfl
      | succ k =>
        change single (coreTurn (k+1) x) (run (machine P m) .dead (pp k)) = single x .finish
        rw [dead_absorb]
        have hc := coreTurn_core x (k+1) hx
        simp [single, Ne.symm hx.1, Ne.symm hc.2]
    · rw [dead_absorb]
      have hc := coreTurn_core x k hx
      simp [single, Ne.symm hx.2, Ne.symm hc.2]

theorem shift_to (x y : Fin (n+1)) : ∃ k, turn x k = y := by
  refine ⟨(n+1)-x.val+y.val, ?_⟩
  rw [←turn_add,turn_to_zero,turn_start]

theorem long_hit (P : Spec l d) (m : Nat) (x : L l) : Hit P m (single (.long x)) := by
  obtain ⟨k,hk⟩ := shift_to x 0
  have e := singleton_turn P (Pos.long (m:=m) x) (by simp [Core]) k
  simp [coreTurn,hk] at e
  rw [←e]
  exact (long_zero_hit P m).more _

theorem short_from (P : Spec l d) {x : S d} (h : Hit P m (single (.short x))) (y : S d) :
    Hit P m (single (.short y)) := by
  obtain ⟨k,hk⟩ := shift_to y x
  have e := singleton_turn P (Pos.short (m:=m) y) (by simp [Core]) k
  simp [coreTurn,hk] at e
  rw [←e]
  exact h.more _

theorem short_pair_hit (P : Spec l d) (m : Nat) :
    Hit P m (pair (.short 0) (.short (turn 0 (q l d)))) := by
  have h := (long_hit P m (P.perm.toFun P.pivot)).b
  convert h using 1
  funext x
  cases x with
  | long i =>
    by_cases h : i=0
    · simp [back,gate,single,pair,h]
    · by_cases e : i=P.pivot
      · simp [back,gate,single,pair,e,P.pivot_ne_zero]
      · have he : P.perm.toFun i ≠ P.perm.toFun P.pivot :=
          fun hh => e (by simpa only [P.perm.left_inv] using congrArg P.perm.invFun hh)
        simp [back,gate,single,pair,h,e,he]
  | short i =>
    by_cases h : i=0 ∨ i=turn 0 (q l d)
    · simp [back,gate,single,pair,h]
    · by_cases e : i=turn 0 (offset l d)
      · have hh : ¬(turn (0 : S d) (offset l d)=0 ∨
            turn (0 : S d) (offset l d)=turn 0 (q l d)) := e ▸ h
        by_cases hm : 0<m <;> simp [back,gate,single,pair,hh,e,chainHead,hm]
      · simp [back,gate,single,pair,h,e]
  | chain i => by_cases hi : i.val+1<m <;> simp [back,gate,nextChain,single,pair,hi]
  | finish | dead => rfl

theorem pair_turn (P : Spec l d) (m : Nat) (x y : S d) (k : Nat) :
    play (machine P m) (pair (.short (turn x k)) (.short (turn y k))) (pp k) =
      pair (.short x) (.short y) := by
  funext a
  rw [play_spec,List.reverse_replicate]
  cases a with
  | long i => rw [run_spin _ _ (by simp [Core])]; rfl
  | short i =>
    rw [run_spin _ _ (by simp [Core])]
    have hi : ∀ j : S d, turn i k = turn j k ↔ i=j := fun j =>
      ⟨turn_inj k, congrArg (fun z => turn z k)⟩
    simp [coreTurn,pair,hi]
  | chain i => rw [run_spin _ _ (by simp [Core])]; rfl
  | dead => rw [dead_absorb]; rfl
  | finish =>
    cases k with
    | zero => rfl
    | succ k =>
      change pair (.short (turn x (k+1))) (.short (turn y (k+1)))
        (run (machine P m) .dead (pp k)) = _
      rw [dead_absorb]
      rfl

theorem shifted_pair_hit (P : Spec l d) (m : Nat) (c : S d) :
    Hit P m (pair (.short c) (.short (turn c (q l d)))) := by
  obtain ⟨k,hk⟩ := shift_to c 0
  have hy : turn (turn c (q l d)) k = turn (0 : S d) (q l d) := by
    rw [turn_add,Nat.add_comm (q l d) k,←turn_add,hk]
  have e := pair_turn P m c (turn c (q l d)) k
  rw [hk,hy] at e
  rw [←e]
  exact (short_pair_hit P m).more _

abbrev dup (l d : Nat) : S d := turn 0 (q l d)
abbrev splice (l d : Nat) : S d := turn 0 (offset l d)
abbrev twice (l d : Nat) : S d := turn 0 (2*q l d)

theorem basic_distinct (hd : 3*q l d ≤ d+1) :
    dup l d ≠ 0 ∧ twice l d ≠ 0 ∧ twice l d ≠ dup l d ∧
    splice l d ≠ 0 ∧ splice l d ≠ dup l d := by
  obtain ⟨hq,hqb,ho,hob,hoq⟩ := splice_bounds hd
  have hb : 2*q l d<d+1 := by omega
  have ev (x : Nat) (hx : x<d+1) : (turn (0 : S d) x).val=x := by
    change (0+x)%(d+1)=x
    simp [Nat.mod_eq_of_lt hx]
  have a := ev _ hqb
  have b := ev _ hb
  have c := ev _ hob
  repeat' apply And.intro
  all_goals intro e; have := congrArg Fin.val e; simp only [a,b,c,Fin.val_zero] at this; omega

def shortPre (m : Nat) (c : S d) : Pos l d m :=
  if c=splice l d then
    if h : 0<m then .chain ⟨m-1, by omega⟩ else .short c
  else .short c

theorem gate_short_incoming (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1)
    (c : S d) (hc : c ≠ 0) (x : Pos l d m) :
    gate P x = .short (turn c (tau d)) ↔ c ≠ dup l d ∧ x = shortPre m c := by
  obtain ⟨_,_,_,hw,hwq⟩ := basic_distinct hd
  have ht (j : S d) : turn j (tau d) = turn c (tau d) ↔ j=c :=
    ⟨turn_inj _, congrArg (fun z => turn z (tau d))⟩
  have hst : turn (0 : S d) (offset l d+tau d) = turn (splice l d) (tau d) :=
    (turn_add _ _ _).symm
  have z : ¬(0 : S d)=c := Ne.symm hc
  cases x with
  | long j =>
    by_cases h : j=0
    · simp [gate,h,shortPre,apply_dite,apply_ite]
    · by_cases e : j=P.pivot <;>
        simp [gate,h,e,P.pivot_ne_zero,ht,z,shortPre,apply_dite,apply_ite]
  | short j =>
    by_cases hj : j=0 ∨ j=dup l d
    · rcases hj with rfl|rfl
      · simp [gate,shortPre,apply_dite,apply_ite,z]
      · simp [gate,shortPre,apply_dite,apply_ite]
        split <;> simp_all [eq_comm]
    · by_cases hs : j=splice l d
      · subst j
        by_cases e : c=splice l d
        · subst c
          by_cases hm : 0<m <;> simp [gate,hw,hwq,chainHead,hm,shortPre,hst]
        · by_cases hm : 0<m <;>
            simp [gate,hw,hwq,chainHead,hm,shortPre,e,hst,ht,Ne.symm e]
      · by_cases e : c=splice l d
        · subst c
          by_cases hm : 0<m <;> simp [gate,hj,hs,shortPre,hm,ht,hwq]
        · have h' : j=c → c≠dup l d := by rintro rfl; exact fun h => hj (Or.inr h)
          simp [gate,hj,hs,shortPre,e,ht]; exact h'
  | chain i =>
    by_cases hi : i.val+1<m
    · by_cases e : c=splice l d
      · have hm : 0<m := by omega
        have ne : i.val ≠ m-1 := by omega
        simp [gate,nextChain,hi,shortPre,e,hm,Fin.ext_iff,ne]
      · simp [gate,nextChain,hi,shortPre,e]
    · by_cases e : c=splice l d
      · have hm : 0<m := Nat.zero_lt_of_lt i.isLt
        have eq : i.val=m-1 := by have := i.isLt; omega
        simp [gate,nextChain,shortPre,e,hm,Fin.ext_iff,eq,hwq,hst]; omega
      · simp [gate,nextChain,hi,shortPre,e,hst,ht,Ne.symm e]
  | finish | dead =>
    by_cases e : c=splice l d
    · by_cases hm : 0<m <;> simp [gate,shortPre,e,hm]
    · simp [gate,shortPre,e]

theorem shortPre_hit (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    Hit P m (single (shortPre m (twice l d))) := by
  obtain ⟨ha,hb,hba,_,_⟩ := basic_distinct hd
  have e : turn (turn (dup l d) (tau d)) (q l d) =
      turn (twice l d) (tau d) := by
    rw [turn_add, Nat.add_comm (tau d) (q l d), turn_add, ← Nat.add_assoc]
    rw [turn_add]; simp only [two_mul]
  have h := shifted_pair_hit P m (turn (dup l d) (tau d))
  rw [e] at h
  have z := h.b
  convert z using 1
  funext x
  simp [back,single,pair,gate_short_incoming P m hd _ ha,
    gate_short_incoming P m hd _ hb,hba]

theorem back_chain (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) (i : Fin m) :
    back P (single (.chain i)) =
      if h : 0 < i.val then single (.chain ⟨i.val-1, by have := i.isLt; omega⟩)
      else single (.short (splice l d)) := by
  have hm : 0<m := Nat.zero_lt_of_lt i.isLt
  obtain ⟨_,_,_,hw,hwq⟩ := basic_distinct hd
  funext x
  by_cases h : 0 < i.val
  · have he : (⟨0,hm⟩ : Fin m) ≠ i := by
      intro e; have := congrArg Fin.val e; simp at this; omega
    simp only [h,dif_pos]
    cases x with
    | long j =>
      by_cases h0 : j=0 <;> by_cases hp : j=P.pivot <;> simp [back,gate,single,h0,hp,P.pivot_ne_zero]
    | short j =>
      by_cases hj : j=0 ∨ j=dup l d <;> by_cases hs : j=splice l d <;>
        simp [back,single,gate,chainHead,hm,hj,hs,he,hw,hwq]
    | chain j =>
      by_cases hj : j.val+1<m
      · have e : j.val+1=i.val ↔ j.val=i.val-1 := by omega
        simp [back,single,gate,nextChain,hj,Fin.ext_iff,e]
      · have e : j.val≠i.val-1 := by have := i.isLt; omega
        simp [back,gate,nextChain,hj,single,Fin.ext_iff,e]
    | finish | dead => rfl
  · have hi : (⟨0,hm⟩ : Fin m) = i := Fin.ext (by change 0=i.val; omega)
    simp only [h]
    cases x with
    | long j =>
      by_cases h0 : j=0 <;> by_cases hp : j=P.pivot <;> simp [back,gate,single,h0,hp,P.pivot_ne_zero]
    | short j =>
      by_cases hj : j=0 ∨ j=dup l d
      · have he : j≠splice l d := fun e => by subst j; exact (hj.elim hw hwq)
        simp [back,gate,single,hj,he]
      · by_cases hs : j=splice l d <;> simp [back,gate,single,chainHead,hm,hj,hs,hi,hw,hwq]
    | chain j =>
      by_cases hj : j.val+1<m
      · have e : j.val+1≠i.val := by omega
        simp [back,gate,nextChain,hj,single,Fin.ext_iff,e]
      · simp [back,gate,nextChain,hj,single]
    | finish | dead => rfl

theorem chain_to_short (P : Spec l d) (hd : 3*q l d ≤ d+1) (i : Fin m)
    (H : Hit P m (single (.chain i))) :
    Hit P m (single (.short (splice l d))) := by
  have r := H.b
  rw [back_chain P m hd] at r
  split at r
  next h =>
    apply chain_to_short P hd _ r
  next => exact r
termination_by i.val
decreasing_by omega

theorem short_hit (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) (x : S d) :
    Hit P m (single (.short x)) := by
  have h := shortPre_hit P m hd
  unfold shortPre at h
  split at h
  · split at h
    · exact short_from P (chain_to_short P hd _ h) x
    · exact short_from P h x
  · exact short_from P h x

theorem chain_hit (P : Spec l d) (hd : 3*q l d ≤ d+1) (i : Fin m) :
    Hit P m (single (.chain i)) := by
  by_cases hi : i.val+1<m
  · have h := (chain_hit P hd (⟨i.val+1,hi⟩ : Fin m)).b
    rw [back_chain P m hd, dif_pos (by simp)] at h
    simpa using h
  · obtain ⟨_,_,_,hw,hwq⟩ := basic_distinct hd
    have hm : 0<m := Nat.zero_lt_of_lt i.isLt
    have e : (⟨m-1, by omega⟩ : Fin m) = i := Fin.ext (by change m-1=i.val; have := i.isLt; omega)
    have h := (short_hit P m hd (turn (splice l d) (tau d))).b
    have hh : back P (single (.short (turn (splice l d) (tau d)))) = single (.chain i) := by
      funext x
      simp [back,single,gate_short_incoming P m hd _ hw,hwq,shortPre,hm,e]
    rw [hh] at h
    exact h
termination_by m-i.val
decreasing_by have := i.isLt; omega

theorem source_separated (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    separation (machine P m) := by
  have hit (x : Pos l d m) (h : x ≠ .dead) : Hit P m (single x) := by
    cases x with
    | finish => exact finish_hit P m
    | long x => exact long_hit P m x
    | short x => exact short_hit P m hd x
    | chain x => exact chain_hit P hd x
    | dead => exact (h rfl).elim
  intro a b same
  have obs (x : Pos l d m) (h : x ≠ .dead) :
      ∀ y, (∀ w, rightLang (machine P m) x w = rightLang (machine P m) y w) → y=x := by
    obtain ⟨w,hw⟩ := hit x h
    intro y sy
    have e := sy w.reverse
    change (machine P m).final (run (machine P m) x w.reverse) =
      (machine P m).final (run (machine P m) y w.reverse) at e
    rw [←play_spec (machine P m) (machine P m).final w x,
      ←play_spec (machine P m) (machine P m).final w y,hw] at e
    simpa [single] using e.symm
  by_cases h : a = .dead
  · by_cases g : b = .dead
    · exact h.trans g.symm
    · exact obs b g a (fun w => (same w).symm)
  · exact (obs a h b same).symm

noncomputable def sourceResiduals (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    ProofIso (Pos l d m) (Residuals (accepts (machine P m))) :=
  originalEquiv _ (source_accessible P m hd) (source_separated P m hd)

def posEquiv (l d m : Nat) : Pos l d m ≃ (L l ⊕ (S d ⊕ (Fin m ⊕ (Unit ⊕ Unit)))) where
  toFun
    | .long x => .inl x
    | .short x => .inr (.inl x)
    | .chain x => .inr (.inr (.inl x))
    | .finish => .inr (.inr (.inr (.inl ())))
    | .dead => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl x => .long x
    | .inr (.inl x) => .short x
    | .inr (.inr (.inl x)) => .chain x
    | .inr (.inr (.inr (.inl _))) => .finish
    | .inr (.inr (.inr (.inr _))) => .dead
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (x|x|x|x|x) <;> rfl

noncomputable instance fintypePos (l d m : Nat) : Fintype (Pos l d m) :=
  Fintype.ofEquiv _ (posEquiv l d m).symm

theorem source_card (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    Nat.card (Residuals (accepts (machine P m))) = (l+1)+(d+1)+m+2 := by
  rw [←Nat.card_congr (Equiv.mk (sourceResiduals P m hd).toFun (sourceResiduals P m hd).invFun (sourceResiduals P m hd).left_inv (sourceResiduals P m hd).right_inv),
    Nat.card_congr (posEquiv l d m)]
  simp
  omega

end ReversalFormal.GeneralGates
