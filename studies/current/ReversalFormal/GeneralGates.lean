import ReversalFormal.Anchors
import Mathlib.Data.Nat.ModEq

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree

abbrev L (l : Nat) := Fin (l+1)
abbrev S (d : Nat) := Fin (d+1)

theorem phase_iff (h : L l) (j : S d) :
    h.val ≡ j.val [MOD (l+1).gcd (d+1)] ↔
      ∃ k < Nat.lcm (l+1) (d+1), turn 0 k = h ∧ turn 0 k = j := by
  constructor
  · intro eq
    let k := Nat.chineseRemainder' eq
    refine ⟨k.val, Nat.chineseRemainder'_lt_lcm eq (by omega) (by omega), ?_, ?_⟩
    · apply Fin.ext
      simpa [turn, Nat.ModEq, Nat.mod_eq_of_lt h.isLt] using k.prop.1
    · apply Fin.ext
      simpa [turn, Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using k.prop.2
  · rintro ⟨k, _, eh, ej⟩
    have a : k ≡ h.val [MOD l+1] := by
      simpa [turn, Nat.ModEq, Nat.mod_eq_of_lt h.isLt] using congrArg Fin.val eh
    have b : k ≡ j.val [MOD d+1] := by
      simpa [turn, Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using congrArg Fin.val ej
    exact (a.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (b.of_dvd (Nat.gcd_dvd_right _ _))

inductive Pos (l d m : Nat) where
  | long : L l → Pos l d m
  | short : S d → Pos l d m
  | chain : Fin m → Pos l d m
  | finish | dead
deriving DecidableEq

structure Spec (l d : Nat) where
  pivot : L l
  pivot_ne_zero : pivot ≠ 0
  perm : ProofIso (L l) (L l)
  fixes_zero : perm.toFun 0 = 0

def q (l d : Nat) := (l+1).gcd (d+1)
def tau (d : Nat) : Nat := if d+1=3 then 0 else 1
def offset (l d : Nat) : Nat := if q l d=1 then 2 else 1

def spin : Pos l d m → Pos l d m
  | .long x => .long (turn x 1)
  | .short x => .short (turn x 1)
  | .chain x => .chain x
  | .finish | .dead => .dead

def nextChain (l d : Nat) (i : Fin m) : Pos l d m :=
  if h : i.val+1<m then .chain ⟨i.val+1,h⟩
  else .short (turn 0 (offset l d + tau d))

def chainHead (l d m : Nat) : Pos l d m :=
  if h : 0<m then .chain ⟨0,h⟩ else .short (turn 0 (offset l d + tau d))

def gate (P : Spec l d) : Pos l d m → Pos l d m
  | .long x => if x=0 then .finish else if x=P.pivot then .short (turn 0 (tau d))
               else .long (P.perm.toFun x)
  | .short x => if x=0 ∨ x=turn 0 (q l d) then .long (P.perm.toFun P.pivot)
                else if x=turn 0 (offset l d) then chainHead l d m
                else .short (turn x (tau d))
  | .chain i => nextChain l d i
  | .finish | .dead => .dead

def machine (P : Spec l d) (m : Nat) : DFA (Pos l d m) :=
  ⟨.long 0, fun x c => if c then spin x else gate P x, fun x =>
    match x with | .finish => true | _ => false⟩

def coreTurn (k : Nat) : Pos l d m → Pos l d m
  | .long x => .long (turn x k)
  | .short x => .short (turn x k)
  | .chain i => .chain i
  | x => x

def Core (x : Pos l d m) : Prop := x ≠ .finish ∧ x ≠ .dead

theorem coreTurn_add (x : Pos l d m) (u v : Nat) :
    coreTurn v (coreTurn u x) = coreTurn (u+v) x := by
  cases x <;> simp [coreTurn,turn_add]

theorem coreTurn_core (x : Pos l d m) (k : Nat) (hx : Core x) :
    Core (coreTurn k x) := by
  cases x <;> simp_all [Core,coreTurn]

theorem run_spin (P : Spec l d) (x : Pos l d m) (hx : Core x) (k : Nat) :
    run (machine P m) x (pp k) = coreTurn k x := by
  induction k generalizing x with
  | zero => cases x <;> simp [pp,coreTurn]
  | succ k ih =>
    rw [show pp (k+1) = true :: pp k from List.replicate_succ,run_cons]
    have e : (machine P m).step x true = coreTurn 1 x := by
      cases x <;> simp_all [Core,machine,spin,coreTurn]
    rw [e, ih _ (coreTurn_core _ _ hx), coreTurn_add, Nat.add_comm]

theorem dead_absorb (P : Spec l d) (m : Nat) (w : Word) :
    run (machine P m) .dead w = .dead := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih

theorem prefix_free (P : Spec l d) (m : Nat) :
    ∀ u v : Word, accepts (machine P m) u = true → v ≠ [] →
      accepts (machine P m) (u++v) = false := by
  intro u v hu hv
  have f : run (machine P m) (.long 0) u = .finish := by
    change (machine P m).final (run (machine P m) (.long 0) u) = true at hu
    generalize run (machine P m) (.long 0) u = x at hu ⊢
    cases x <;> simp_all [machine]
  change (machine P m).final (run (machine P m) (.long 0) (u++v)) = false
  rw [run_append,f]
  cases v with
  | nil => exact (hv rfl).elim
  | cons a v =>
    rw [run_cons]
    have e : (machine P m).step .finish a = .dead := by cases a <;> rfl
    rw [e,dead_absorb]
    rfl


theorem isPrefixFree (P : Spec l d) (m : Nat) :
    prefixFree (accepts (machine P m)) := by
  intro u v hu hv
  by_contra n
  rw [prefix_free P m u v hu n] at hv
  contradiction

theorem coreTurn_period (x : Pos l d m) :
    coreTurn (Nat.lcm (l+1) (d+1)) x = x := by
  have per {p : Nat} (x : Fin (p+1)) {k : Nat} (hd : p+1 ∣ k) : turn x k=x := by
    rw [←turn_eq_of_mod x (show 0%(p+1)=k%(p+1) by
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hd]),CoprimeThree.turn_zero]
  cases x with
  | long x => simp [coreTurn,per x (Nat.dvd_lcm_left _ _)]
  | short x => simp [coreTurn,per x (Nat.dvd_lcm_right _ _)]
  | chain | finish | dead => rfl

def coreGate (P : Spec l d) (k : Nat) (x : Pos l d m) : Pos l d m :=
  coreTurn k (gate P (coreTurn (Nat.lcm (l+1) (d+1)-k) x))

/-- Exact real-word implementation of the conjugated gate on core inputs,
including the edge to the final state. -/
theorem coreGate_word (P : Spec l d) (x : Pos l d m) (hx : Core x) (k : Nat)
    (_hk : k ≤ Nat.lcm (l+1) (d+1)) (X : Mask (Pos l d m))
    (hf : X .finish = false) (hz : X .dead = false) :
    play (machine P m) X ((pp k ++ bb) ++ pp (Nat.lcm (l+1) (d+1)-k)) x =
      X (coreGate P k x) := by
  rw [play_spec, List.reverse_append, List.reverse_append, List.reverse_replicate,
    List.reverse_replicate, run_append,run_spin P x hx]
  change X (run (machine P m) (gate P (coreTurn _ x)) (pp k)) = _
  unfold coreGate
  generalize gate P (coreTurn (Nat.lcm (l+1) (d+1)-k) x) = y at *
  cases y with
  | long x => rw [run_spin _ _ (by simp [Core])]
  | short x => rw [run_spin _ _ (by simp [Core])]
  | chain x => rw [run_spin _ _ (by simp [Core])]
  | dead => rw [dead_absorb]; rfl
  | finish =>
    cases k with
    | zero => rfl
    | succ k =>
      change X (run (machine P m) .dead (pp k)) = X .finish
      rw [dead_absorb,hf,hz]

theorem turn_anchor {n k H : Nat} (h : Fin (n+1)) (hd : n+1 ∣ H)
    (hk : k≤H) (_hh : turn 0 k = h) :
    (∀ x : Fin (n+1), turn (turn x k) (H-k)=x) ∧
    ∀ x b : Fin (n+1), turn x (H-k)=b ↔ x=turn b k := by
  have cancel (x : Fin (n+1)) : turn (turn x k) (H-k)=x := by
    rw [turn_add,Nat.add_sub_of_le hk]
    apply Fin.ext
    change (x.val+H)%(n+1)=x.val
    rw [←Nat.mod_add_mod, Nat.add_comm (x.val%(n+1)) H, ←Nat.mod_add_mod,
      Nat.mod_eq_zero_of_dvd hd,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt x.isLt]
  refine ⟨cancel,?_⟩
  intro x b
  constructor
  · intro e
    apply turn_inj (H-k)
    rw [e,cancel]
  · rintro rfl
    exact cancel b

/-- The exceptional duplicate rows and the splice are kept separate;
applicable for every phase, not only when lengths are coprime. -/
theorem coreGate_short (P : Spec l d) {k : Nat} (hk : k ≤ Nat.lcm (l+1) (d+1))
    (x : S d) :
    coreGate (m:=m) P k (.short x) =
      if x = turn 0 k ∨ x = turn (turn 0 (q l d)) k then
        .long (turn (P.perm.toFun P.pivot) k)
      else if x = turn (turn 0 (offset l d)) k then coreTurn k (chainHead l d m)
      else .short (turn x (tau d)) := by
  obtain ⟨cancel, eq⟩ := turn_anchor (turn 0 k : S d) (Nat.dvd_lcm_right (l+1) (d+1)) hk rfl
  have f := cancel x
  rw [turn_add,Nat.add_sub_of_le hk] at f
  have e : turn (turn x (Nat.lcm (l+1) (d+1)-k)) (tau d+k)=turn x (tau d) := by
    rw [Nat.add_comm (tau d) k,turn_add,←Nat.add_assoc,Nat.sub_add_cancel hk,←turn_add,f]
  unfold coreGate
  rw [coreTurn.eq_2,gate.eq_2]
  simp only [eq]
  rw [apply_ite (coreTurn k)]
  congr 1
  rw [apply_ite (coreTurn k),coreTurn.eq_2]
  rw [turn_add (turn x (Nat.lcm (l+1) (d+1)-k)) (tau d) k, e]

theorem coreGate_long (P : Spec l d) {k : Nat} (hk : k ≤ Nat.lcm (l+1) (d+1))
    (x : L l) :
    coreGate (m:=m) P k (.long x) =
      if x = turn 0 k then .finish
      else if x = turn P.pivot k then .short (turn (turn 0 (tau d)) k)
      else .long (turn (P.perm.toFun (turn x (Nat.lcm (l+1) (d+1)-k))) k) := by
  obtain ⟨_, eq⟩ := turn_anchor (turn 0 k : L l) (Nat.dvd_lcm_left (l+1) (d+1)) hk rfl
  unfold coreGate
  rw [coreTurn.eq_1,gate.eq_1]
  simp only [eq]
  rw [apply_ite (coreTurn k),apply_ite (coreTurn k)]
  rfl

theorem coreGate_chain (P : Spec l d) (k : Nat) (x : Fin m) :
    coreGate P k (.chain x) =
      if h : x.val+1<m then .chain ⟨x.val+1,h⟩
      else .short (turn (turn 0 (offset l d + tau d)) k) := by
  unfold coreGate
  rw [coreTurn.eq_3,gate.eq_3]
  unfold nextChain
  by_cases h : x.val+1<m <;> simp [h,coreTurn]


/-- Under the length conditions of the generalized witness the splice
is distinct from both entries of the duplicated source. -/
theorem splice_bounds (hd : 3*q l d ≤ d+1) :
    0 < q l d ∧ q l d < d+1 ∧
    0 < offset l d ∧ offset l d < d+1 ∧ offset l d ≠ q l d := by
  have qp : 0 < q l d := Nat.gcd_pos_of_pos_left _ (by omega)
  unfold offset
  split <;> omega

theorem source_accessible (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    accessible (machine P m) := by
  have long (x : L l) : ∃ w, run (machine P m) (.long 0) w = .long x := by
    refine ⟨pp x.val, ?_⟩
    rw [run_spin _ _ (by simp [Core])]
    simp [coreTurn,turn_start]
  have stepgate (x : Pos l d m) : run (machine P m) x bb = gate P x := rfl
  obtain ⟨w, hw⟩ := long P.pivot
  have shortSeed : run (machine P m) (.long 0) (w++bb) = .short (turn 0 (tau d)) := by
    rw [run_append,hw,stepgate]
    simp [gate,P.pivot_ne_zero]
  have short (x : S d) : ∃ w, run (machine P m) (.long 0) w = .short x := by
    refine ⟨(w++bb) ++ pp ((d+1)-(turn (0 : S d) (tau d)).val+x.val), ?_⟩
    rw [run_append,shortSeed,run_spin _ _ (by simp [Core])]
    change Pos.short (turn _ (_+x.val)) = Pos.short x
    rw [←turn_add,CoprimeThree.turn_to_zero,turn_start]
  have chain (i : Fin m) : ∃ w, run (machine P m) (.long 0) w = .chain i := by
    induction n : i.val generalizing i with
    | zero =>
      obtain ⟨_, hq, hp, hb, hneq⟩ := splice_bounds hd
      let c : S d := ⟨offset l d,hb⟩
      obtain ⟨v, hv⟩ := short c
      have e0 : c ≠ 0 := by intro h; have e := congrArg Fin.val h; change offset l d=0 at e; omega
      have eq : c ≠ turn 0 (q l d) := by
        intro h; have e := congrArg Fin.val h
        change offset l d = (0+q l d)%(d+1) at e
        simp only [Nat.zero_add,Nat.mod_eq_of_lt hq] at e
        exact hneq e
      have ec : turn (0 : S d) (offset l d) = c := turn_start c
      refine ⟨v++bb,?_⟩
      rw [run_append,hv,stepgate]
      have hi : 0 < m := by have := i.isLt; omega
      have ei : (⟨0,hi⟩ : Fin m)=i := Fin.ext n.symm
      simp [gate,e0,eq,ec,chainHead,hi,ei]
    | succ k ih =>
      have hn : k < m := by have := i.isLt; omega
      obtain ⟨v,hv⟩ := ih ⟨k,hn⟩ rfl
      refine ⟨v++bb,?_⟩
      rw [run_append,hv,stepgate]
      have hi : k+1<m := by have := i.isLt; omega
      have ei : (⟨k+1,hi⟩ : Fin m)=i := Fin.ext n.symm
      simp [gate,nextChain,hi,ei]
  intro x
  change ∃ w, run (machine P m) (.long 0) w = x
  cases x with
  | long x => exact long x
  | short x => exact short x
  | chain x => exact chain x
  | finish => exact ⟨bb,rfl⟩
  | dead => exact ⟨bb++bb,rfl⟩


/-- This closes the minimal-reverse semantics bridge for the whole concrete
family: the remaining problem is to classify the reached core masks. -/
noncomputable def reverseResiduals (P : Spec l d) (m : Nat) (hd : 3*q l d ≤ d+1) :
    ProofIso (Reached (machine P m)) (Residuals (reverseLang (accepts (machine P m)))) :=
  reversedEquiv _ (source_accessible P m hd)

theorem nonempty_reverse_core (P : Spec l d) (w : Word) (hw : w ≠ []) :
    play (machine P m) (machine P m).final w .finish = false ∧
    play (machine P m) (machine P m).final w .dead = false := by
  rw [play_spec,play_spec,dead_absorb]
  have hr : w.reverse ≠ [] := by simpa using hw
  cases e : w.reverse with
  | nil => exact (hr e).elim
  | cons a u =>
    rw [run_cons]
    have e : (machine P m).step .finish a = .dead := by cases a <;> rfl
    rw [e,dead_absorb]
    exact ⟨rfl,rfl⟩

theorem compatible_actual_gate (P : Spec l d) (h : L l) (j : S d)
    (hc : h.val ≡ j.val [MOD q l d]) (X : Mask (Pos l d m))
    (hf : X .finish = false) (hz : X .dead = false) :
    ∃ (k : Nat) (w : Word),
      k < Nat.lcm (l+1) (d+1) ∧ turn 0 k = h ∧ turn 0 k = j ∧
      ∀ x, Core x → play (machine P m) X w x = X (coreGate P k x) := by
  obtain ⟨k,hk,hl,hs⟩ := (phase_iff h j).1 hc
  refine ⟨k, (pp k++bb)++pp (Nat.lcm (l+1) (d+1)-k), hk,hl,hs,?_⟩
  intro x hx
  exact coreGate_word P x hx k (Nat.le_of_lt hk) X hf hz

end ReversalFormal.GeneralGates
