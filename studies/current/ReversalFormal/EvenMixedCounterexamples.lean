import ReversalFormal.EvenMixedInvariant
import Mathlib.Data.Fin.VecNotation

namespace ReversalFormal.GeneralGates.EvenMixed
open ReversalFormal
open ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn single emptyMask)

abbrev State := Pos 5 7 1

def piFin : Fin 6→Fin 6 := ![0,2,3,5,4,1]
def piBack : Fin 6→Fin 6 := ![0,5,1,2,4,3]

def twisted : Spec 5 7 where
  pivot := 1
  pivot_ne_zero := by decide
  perm := ⟨piFin,piBack,by intro x; fin_cases x <;> decide,by intro x; fin_cases x <;> decide⟩
  fixes_zero := rfl

def straight : Spec 5 7 := standardSpec 5 7 (by decide)

def alternatingTarget : Mask State := fun x => x==.short 1 || x==.short 5

def blockedTarget : Mask State := fun
  | .long u => u.val==1 || u.val==2 || u.val==3 || u.val==4
  | .short u => u.val==0 || u.val==1 || u.val==3 || u.val==4
  | _ => false

def alternatingWord : Word :=
  [false,true,true,true,true,true,false,false,true,false]

/-- A concrete actual word reaches an alternating short phase in the mixed
even case. This is a witness, not a search assertion. -/
theorem alternating_phase_reached : Hit straight 1 alternatingTarget := by
  refine ⟨alternatingWord,?_⟩
  funext z
  cases z with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

theorem alternatingTarget_odd :
    alternatingTarget (.short 1)=true ∧ alternatingTarget (.short 3)=false ∧
    alternatingTarget (.short 5)=true ∧ alternatingTarget (.short 7)=false := by decide

theorem blockedTarget_has_local_phase : HasLocalPhase blockedTarget := ⟨5,by unfold bothPhase; decide⟩

def rows : List State :=
  (List.finRange 6).map Pos.long ++ (List.finRange 8).map Pos.short ++ [.chain 0,.finish,.dead]

theorem rows_all (z : State) : z∈rows := by
  cases z with
  | long x => fin_cases x <;> decide
  | short x => fin_cases x <;> decide
  | chain i => fin_cases i <;> decide
  | finish | dead => decide

def row (k : Nat) (z : State) : State := gate twisted (coreTurn k z)

def forced (k : Nat) (z : State) : Option Bool :=
  (rows.find? (fun w => row k w==z)).map blockedTarget

def gateContradiction (k : Nat) : Bool :=
  (forced k .finish == some true) || (forced k .dead == some true) ||
    rows.any (fun w => forced k (row k w)==some (!blockedTarget w))

def predecessorContradiction (k i : Nat) : Bool :=
  (forced k (.long (turn 0 i))==some true) ||
    match forced k (.short (turn 0 i)), forced k (.short (turn (dup 5 7) i)) with
    | some x,some y => x != y
    | _,_ => false

theorem forced_sound (k : Nat) (Y : Mask State)
    (H : rotated (pre (machine twisted 1) false Y) k=blockedTarget)
    (z : State) (b : Bool) (E : forced k z=some b) : Y z=b := by
  unfold forced at E
  cases F : rows.find? (fun w => row k w==z) with
  | none => simp [F] at E
  | some w =>
    have test := List.find?_some F
    have eq : row k w=z := by simpa using test
    have wr : blockedTarget w=b := by simpa [F] using E
    have J := congrFun H w
    change Y (row k w)=blockedTarget w at J
    rwa [eq,wr] at J

theorem gateContradiction_sound (k : Nat) (Y : Mask State) (Yc : CoreOnly Y)
    (H : rotated (pre (machine twisted 1) false Y) k=blockedTarget) :
    gateContradiction k=false := by
  by_contra! C
  have K : gateContradiction k=true := Bool.eq_true_of_not_eq_false C
  unfold gateContradiction at K
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at K
  rcases K with (A|A)|⟨z,_,B⟩
  · exact Bool.false_ne_true (Yc.1.symm.trans (forced_sound k Y H .finish true A))
  · exact Bool.false_ne_true (Yc.2.symm.trans (forced_sound k Y H .dead true A))
  · have J := congrFun H z
    change Y (row k z)=blockedTarget z at J
    have neg := forced_sound k Y H (row k z) (!blockedTarget z) B
    exact Bool.not_ne_self _ (neg.symm.trans J)

theorem predecessorContradiction_sound (k i : Nat) (Y : Mask State)
    (H : rotated (pre (machine twisted 1) false Y) k=blockedTarget) (P : bothPhase Y i) :
    predecessorContradiction k i=false := by
  by_contra! C
  have E : predecessorContradiction k i=true := Bool.eq_true_of_not_eq_false C
  unfold predecessorContradiction at E
  rw [Bool.or_eq_true] at E
  rcases E with E|E
  · exact Bool.false_ne_true (P.1.symm.trans (forced_sound k Y H _ true (beq_iff_eq.1 E)))
  · cases X : forced k (.short (turn 0 i)) with
    | none => simp [X] at E
    | some x =>
      cases Z : forced k (.short (turn (dup 5 7) i)) with
      | none => simp [X,Z] at E
      | some z =>
        have K : x≠z := by simpa [X,Z] using E
        exact K ((forced_sound k Y H _ x X).symm.trans (P.2.trans (forced_sound k Y H _ z Z)))

def checkedPhase (k : Nat) : Bool :=
  gateContradiction k || (List.range 24).all (predecessorContradiction k)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
theorem blocked_phase_certificate (k : Fin 24) : checkedPhase k.val=true := by
  fin_cases k <;> decide

theorem blockedTarget_not_empty : blockedTarget≠emptyMask := by
  intro E
  have J := congrFun E (.long (1:Fin 6))
  contradiction

theorem blockedTarget_not_single (k : Nat) : blockedTarget≠rotated (single (.long 0)) k := by
  intro E
  have A := congrFun E (.short (0:Fin 8))
  change (true:Bool)=false at A
  contradiction

/-- Every possible final gate is rejected by a checked finite certificate:
either the two output rows conflict, or every predecessor violates the
necessary phase invariant. No BFS or assertion under a reachability oracle. -/
theorem blockedTarget_unreachable : ¬Hit twisted 1 blockedTarget := by
  rintro ⟨w,E⟩
  have nw : w≠[] := by
    rintro rfl
    have H := congrFun E .finish
    contradiction
  rcases general_last_gate twisted w nw with H|⟨k,H⟩|⟨Y,k,v,hv,HY,H⟩
  · exact blockedTarget_not_empty (E.symm.trans H)
  · exact blockedTarget_not_single k (E.symm.trans H)
  · have Yc : CoreOnly Y := HY.symm ▸ nonempty_reverse_core twisted v hv
    have phase : HasLocalPhase Y := HY.symm ▸ reachable_has_local_phase (by decide) twisted v hv
    obtain ⟨i,I⟩ := (local_phase_iff_small Y).1 phase
    let j : Fin 24 := ⟨k%24,Nat.mod_lt _ (by decide)⟩
    have R : rotated (pre (machine twisted 1) false Y) j.val=blockedTarget := by
      have K := rotated_mod (pre (machine twisted 1) false Y) k
      exact K.symm.trans (H.symm.trans E)
    have check := blocked_phase_certificate j
    unfold checkedPhase at check
    rw [gateContradiction_sound j.val Y Yc R,Bool.false_or] at check
    have J := (List.all_eq_true.1 check) i.val (List.mem_range.2 i.isLt)
    rw [predecessorContradiction_sound j.val i.val Y R I] at J
    contradiction


def explicitPredecessor (k : Nat) : Mask State := fun z => (forced k z).getD false

theorem predecessor_seven_core : CoreOnly (explicitPredecessor 7) := by
  unfold CoreOnly
  constructor <;> decide

theorem predecessor_nineteen_core : CoreOnly (explicitPredecessor 19) := by
  unfold CoreOnly
  constructor <;> decide

theorem predecessor_seven_actual :
    rotated (pre (machine twisted 1) false (explicitPredecessor 7)) 7=blockedTarget := by
  funext z
  cases z with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

theorem predecessor_nineteen_actual :
    rotated (pre (machine twisted 1) false (explicitPredecessor 19)) 19=blockedTarget := by
  funext z
  cases z with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

/-- The obstruction occurs at the preceding layer, not at the target:
every compatible core predecessor already fails the local-phase invariant. -/
theorem every_predecessor_fails_local (k : Nat) (Y : Mask State) (Yc : CoreOnly Y)
    (H : rotated (pre (machine twisted 1) false Y) k=blockedTarget) :
    ¬HasLocalPhase Y := by
  intro phase
  obtain ⟨i,I⟩ := (local_phase_iff_small Y).1 phase
  let j : Fin 24 := ⟨k%24,Nat.mod_lt _ (by decide)⟩
  have R : rotated (pre (machine twisted 1) false Y) j.val=blockedTarget :=
    (rotated_mod (pre (machine twisted 1) false Y) k).symm.trans H
  have check := blocked_phase_certificate j
  unfold checkedPhase at check
  rw [gateContradiction_sound j.val Y Yc R,Bool.false_or] at check
  have J := (List.all_eq_true.1 check) i.val (List.mem_range.2 i.isLt)
  rw [predecessorContradiction_sound j.val i.val Y R I] at J
  contradiction

end ReversalFormal.GeneralGates.EvenMixed
