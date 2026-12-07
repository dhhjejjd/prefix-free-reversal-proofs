import ReversalFormal.ConcreteUpper

namespace ReversalFormal.CoprimeThree
open ReversalFormal

theorem turn_mod_period (x : Fin (m+1)) (k : Nat) :
    turn x (k%(m+1)) = turn x k := by
  apply Fin.ext
  change (x.val+k%(m+1))%(m+1) = (x.val+k)%(m+1)
  exact Nat.add_mod_mod _ _ _

theorem turn_eq_of_mod (x : Fin (m+1)) {j k : Nat}
    (e : j%(m+1)=k%(m+1)) : turn x j = turn x k := by
  rw [←turn_mod_period x j,←turn_mod_period x k,e]

/-- Explicit CRT for an arbitrary long site and an arbitrary one of the
three short sites. No independence of rotations is an assumed axiom. -/
theorem select_phase (hc : (m+1)%3≠0) (h : Long m) (j : Short) :
    ∃ k : Nat, k < 3*(m+1) ∧ turn 0 k = h ∧ turn 0 k = j := by
  have hl := h.isLt
  have hj := j.isLt
  have find : h.val%3=j.val ∨ (h.val+(m+1))%3=j.val ∨ (h.val+2*(m+1))%3=j.val := by
    rw [Nat.add_mod h.val (m+1) 3, Nat.add_mod h.val (2*(m+1)) 3, Nat.mul_mod 2 (m+1) 3]
    have hr : h.val%3=0 ∨ h.val%3=1 ∨ h.val%3=2 := by omega
    have mr : (m+1)%3=1 ∨ (m+1)%3=2 := by omega
    have jr : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
    rcases hr with h0|h1|h2 <;> rcases mr with m1|m2 <;> rcases jr with j0|j1|j2 <;> simp_all
  have long (r : Nat) : turn 0 (h.val+r*(m+1))=h := by
    apply Fin.ext
    change (0+(h.val+r*(m+1)))%(m+1)=h.val
    simp [Nat.mod_eq_of_lt hl]
  have sh (k : Nat) (he : k%3=j.val) : turn 0 k=j := by
    apply Fin.ext
    simpa [turn] using he
  rcases find with e|e|e
  · exact ⟨h.val,by omega,turn_start h,sh _ e⟩
  · refine ⟨h.val+(m+1),by omega,?_,sh _ e⟩
    simpa using long 1
  · exact ⟨h.val+2*(m+1),by omega,long 2,sh _ e⟩

structure Tape (m : Nat) where
  long : Long m → Bool
  short : Short → Bool

def Tape.asMask (T : Tape m) : Mask (Pos m)
  | .long x => T.long x
  | .short x => T.short x
  | .finish | .dead => false

theorem Tape.asMask_inj : Function.Injective (Tape.asMask (m:=m)) := by
  rintro ⟨XL,XS⟩ ⟨YL,YS⟩ h
  have a : XL=YL := funext (fun x => congrFun h (.long x))
  have b : XS=YS := funext (fun x => congrFun h (.short x))
  cases a; cases b; rfl

def Tape.rotate (T : Tape m) (k : Nat) : Tape m :=
  ⟨fun x => T.long (turn x k),fun x => T.short (turn x k)⟩

theorem Tape.rotate_asMask (P : Spec m) (T : Tape m) (k : Nat) :
    play (machine P) T.asMask (pp k) = (T.rotate k).asMask := by
  funext q
  rw [play_spec,List.reverse_replicate]
  cases q with
  | long x => rw [run_pp_long]; rfl
  | short x => rw [run_pp_short]; rfl
  | dead => rw [run_dead]; rfl
  | finish =>
    cases k with
    | zero => rfl
    | succ k => rw [List.replicate_succ,run_finish_nonempty]; rfl

def baseTapeGate (P : Spec m) (T : Tape m) : Tape m :=
  ⟨fun x => if x=0 then false else if x=P.pivot then T.short 0 else T.long (P.perm.toFun x),
   fun j => if j=0∨j=1 then T.long (P.perm.toFun P.pivot) else T.short j⟩

theorem baseTapeGate_asMask (P : Spec m) (T : Tape m) :
    pre (machine P) false T.asMask = (baseTapeGate P T).asMask := by
  funext q
  cases q with
  | long x =>
    change Tape.asMask T (gate P (.long x)) = _
    by_cases h0 : x=0 <;> by_cases ha : x=P.pivot <;> simp [Tape.asMask,gate,h0,ha,baseTapeGate,P.pivot_ne_zero]
  | short j =>
    change Tape.asMask T (gate P (.short j)) = _
    by_cases h : j=0∨j=1 <;> simp [Tape.asMask,gate,baseTapeGate,h]
  | finish => rfl
  | dead => rfl

def localGate (P : Spec m) (k : Nat) (T : Tape m) : Tape m :=
  (baseTapeGate P (T.rotate k)).rotate (3*(m+1)-k)

theorem localGate_program (P : Spec m) (k : Nat) (T : Tape m) :
    play (machine P) T.asMask ((pp k ++ bb) ++ pp (3*(m+1)-k)) =
      (localGate P k T).asMask := by
  rw [play_append,play_append,Tape.rotate_asMask]
  change play (machine P) (pre (machine P) false (T.rotate k).asMask) _ = _
  rw [baseTapeGate_asMask,Tape.rotate_asMask]
  rfl

theorem back_front_long (x : Long m) {k : Nat} (hk : k ≤ 3*(m+1)) :
    turn (turn x k) (3*(m+1)-k)=x := by
  rw [turn_add,Nat.add_sub_of_le hk]
  apply Fin.ext
  change (x.val+3*(m+1))%(m+1) = x.val
  simp [Nat.mod_eq_of_lt x.isLt]

theorem back_front_short (x : Short) {k : Nat} (hk : k ≤ 3*(m+1)) :
    turn (turn x k) (3*(m+1)-k)=x := by
  rw [turn_add,Nat.add_sub_of_le hk]
  apply Fin.ext
  change (x.val+3*(m+1))%3 = x.val
  rw [Nat.mul_comm 3 (m+1)]
  simp [Nat.mod_eq_of_lt x.isLt]

def relabelLong (P : Spec m) (k : Nat) (x : Long m) : Long m :=
  turn (P.perm.toFun (turn x (3*(m+1)-k))) k

/-- Actual arbitrary-rearrangement long row of the conjugate gate. -/
theorem localGate_long (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (T : Tape m) (x : Long m) :
    (localGate P k T).long x =
    if x=turn 0 k then false else
      if x=turn P.pivot k then T.short (turn 0 k)
      else T.long (relabelLong P k x) := by
  have e0 : turn x (3*(m+1)-k)=0 ↔ x=turn 0 k := by
    constructor
    · intro he
      apply turn_inj (3*(m+1)-k)
      simpa [back_front_long 0 hk] using he
    · intro he
      rw [he,back_front_long _ hk]
  have e1 : turn x (3*(m+1)-k)=P.pivot ↔ x=turn P.pivot k := by
    constructor
    · intro he
      apply turn_inj (3*(m+1)-k)
      simpa [back_front_long P.pivot hk] using he
    · intro he
      rw [he,back_front_long _ hk]
  simp only [localGate,Tape.rotate,baseTapeGate,relabelLong,e0,e1]

/-- Short row of the same actual conjugate. The remaining slot copies
itself since the 3-ring gate has no fixed chain and uses no internal offset. -/
theorem localGate_short (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (T : Tape m) (x : Short) :
    (localGate P k T).short x =
    if x=turn 0 k ∨ x=turn 1 k then
      T.long (turn (P.perm.toFun P.pivot) k)
    else T.short x := by
  have ee (v : Short) : turn x (3*(m+1)-k)=v ↔ x=turn v k := by
    constructor
    · intro he
      apply turn_inj (m:=2) (3*(m+1)-k)
      simpa [back_front_short v hk] using he
    · intro he
      rw [he,back_front_short _ hk]
  have er : turn (turn x (3*(m+1)-k)) k=x := by
    rw [turn_add, show 3*(m+1)-k+k=k+(3*(m+1)-k) from Nat.add_comm _ _, ←turn_add]
    exact back_front_short x hk
  simp only [localGate, Tape.rotate, baseTapeGate, ee,er]

#print axioms select_phase
#print axioms localGate_program
#print axioms localGate_long
#print axioms localGate_short
end ReversalFormal.CoprimeThree
