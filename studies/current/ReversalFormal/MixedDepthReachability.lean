import ReversalFormal.ParityCrossingObstruction
import ReversalFormal.GeneralInverseSemantics

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_zero single emptyMask)

private abbrev period (l d : Nat) := Nat.lcm (l+1) (d+1)

theorem rotated_before_after (T : Mask (Pos l d m)) (k : Fin (period l d)) :
    rotated (rotated T (period l d-k.val)) k.val=T ∧
    rotated (rotated T k.val) (period l d-k.val)=T := by
  have E : k.val+(period l d-k.val)=period l d := Nat.add_sub_of_le (Nat.le_of_lt k.isLt)
  have F : (period l d-k.val)+k.val=period l d := by rw [Nat.add_comm,E]
  have p : rotated T (period l d)=T := funext (fun z => congrArg T (coreTurn_period z))
  exact ⟨by rw [rotated_comp,E,p],by rw [rotated_comp,F,p]⟩

def GateSeed (T : Mask (Pos l d m)) : Prop :=
  T=emptyMask ∨ ∃ k : Fin (period l d), T=rotated (single (.long 0)) k.val

private theorem seed_unrotate (T : Mask (Pos l d m)) (k : Nat) :
    GateSeed T → GateSeed (rotated T k) := by
  rintro (E|⟨i,E⟩)
  · left; rw [E]; rfl
  · right
    let j : Fin (period l d) := ⟨(k+i.val)%(period l d),
      Nat.mod_lt _ (Nat.lcm_pos (by omega) (by omega))⟩
    exact ⟨j,by rw [E,rotated_comp,rotated_mod _ (k+i.val)]⟩

/-- Exact bounded inverse grammar: a seed or one more ordinary gate
followed by a rotation. It is independent of phase parity and placement. -/
def GateDepth (P : Spec l d) (m : Nat) : Nat → Mask (Pos l d m) → Prop
  | 0,T => GateSeed T
  | n+1,T => GateSeed T ∨
      ∃ (k : Fin (period l d)) (Y : Mask (Pos l d m)),
        CoreOnly Y ∧ back P Y=rotated T (period l d-k.val) ∧ GateDepth P m n Y

private theorem spin_hit (P : Spec l d) {T : Mask (Pos l d m)} (C : CoreOnly T)
    (H : Hit P m T) (k : Nat) : Hit P m (rotated T k) := by
  obtain ⟨w,E⟩ := H
  refine ⟨w++CoprimeThree.pp k,?_⟩
  rw [play_append,E,spin_play_eq P T C]

private theorem gate_depth_sound (P : Spec l d) (m : Nat) (n : Nat) (T : Mask (Pos l d m))
    (H : GateDepth P m n T) : Hit P m T := by
  have seeded (T : Mask (Pos l d m)) : GateSeed T → Hit P m T := by
    rintro (rfl|⟨k,rfl⟩)
    · exact hit_empty_general P m
    · exact spin_hit P ⟨rfl,rfl⟩ (long_zero_hit P m) k.val
  induction n generalizing T with
  | zero => exact seeded T H
  | succ n ih =>
    rcases H with S|⟨k,Y,YC,E,R⟩
    · exact seeded T S
    have HY := ih Y R
    obtain ⟨w,W⟩ := HY
    have HH : Hit P m (back P Y) := ⟨w++[false],by rw [play_append,W]; rfl⟩
    have H' := spin_hit P (core_pre P false YC) HH k.val
    change Hit P m (rotated (back P Y) k.val) at H'
    rwa [E,(rotated_before_after T k).1] at H'

private theorem depth_spin (P : Spec l d) (m : Nat) (n : Nat) (T : Mask (Pos l d m)) (j : Nat)
    (H : GateDepth P m n T) : GateDepth P m n (rotated T j) := by
  cases n with
  | zero => exact seed_unrotate T j H
  | succ n =>
    rcases H with S|⟨k,Y,YC,E,R⟩
    · exact Or.inl (seed_unrotate T j S)
    have A : T=rotated (back P Y) k.val := by rw [E,(rotated_before_after T k).1]
    let i : Fin (period l d) := ⟨(j+k.val)%(period l d),
      Nat.mod_lt _ (Nat.lcm_pos (by omega) (by omega))⟩
    have B : rotated T j=rotated (back P Y) i.val := by
      rw [A,rotated_comp,rotated_mod _ (j+k.val)]
    exact Or.inr ⟨i,Y,YC,by rw [B,(rotated_before_after (back P Y) i).2],R⟩

private theorem depth_gate (P : Spec l d) (n : Nat) (T : Mask (Pos l d m))
    (C : CoreOnly T) (H : GateDepth P m n T) : GateDepth P m (n+1) (back P T) := by
  let k : Fin (period l d) := ⟨0,Nat.lcm_pos (by omega) (by omega)⟩
  refine Or.inr ⟨k,T,C,?_ ,H⟩
  change back P T=rotated (back P T) (period l d)
  exact (funext (fun z => congrArg (back P T) (coreTurn_period z))).symm

theorem gateDepth_complete (P : Spec l d) (m : Nat) (w : Word) (wn : w≠[]) :
    ∃ b≤w.length, GateDepth P m b (play (machine P m) (machine P m).final w) := by
  induction w using List.reverseRecOn with
  | nil => exact (wn rfl).elim
  | append_singleton w a ih =>
    by_cases E : w=[]
    · subst w
      cases a
      · refine ⟨0,by simp,Or.inr ⟨⟨0,Nat.lcm_pos (by omega) (by omega)⟩,?_⟩⟩
        change pre (machine P m) false (machine P m).final=rotated (single (.long 0)) 0
        rw [first_pre]
        funext x
        cases x <;> simp [rotated,coreTurn,CoprimeThree.turn_zero]
      · exact ⟨0,by simp,Or.inl (by funext x; cases x <;> rfl)⟩
    obtain ⟨b,L,B⟩ := ih E
    rw [play_append]
    cases a
    · exact ⟨b+1,by simp; omega,depth_gate P b _ (nonempty_reverse_core P w E) B⟩
    · have C := nonempty_reverse_core (m:=m) P w E
      have H := depth_spin P m b _ 1 B
      change ∃ b≤(w++[true]).length, GateDepth P m b (pre (machine P m) true (play (machine P m) (machine P m).final w))
      rw [pre_spin_is_rotated P _ C]
      exact ⟨b,by simp; omega,H⟩

theorem hit_iff_gateDepth (P : Spec l d) (m : Nat) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ ∃ b, GateDepth P m b T := by
  constructor
  · rintro ⟨w,E⟩
    have N : w≠[] := by
      rintro rfl
      have F := congrFun E (.finish : Pos l d m)
      change true=T .finish at F
      rw [C.1] at F
      contradiction
    obtain ⟨b,_,H⟩ := gateDepth_complete P m w N
    exact ⟨b,E ▸ H⟩
  · rintro ⟨b,B⟩
    exact gate_depth_sound P m b T B

/-- The executable predecessor list uses four choices, not all 2^(L+D+m)
possible predecessors. The local test can safely reject candidate outputs. -/
def localPredecessors (P : Spec l d) (T : Mask (Pos l d m)) : List (Mask (Pos l d m)) :=
  (List.finRange (period l d)).flatMap fun k =>
    let U := rotated T (period l d-k.val)
    if !U (.long 0) && U (.short 0)==U (.short (dup l d)) then
      [false,true].flatMap fun a => [false,true].map fun b =>
        fun z => if z=.long 0 then a else if z=freeShort l d m then b else canonicalCandidate P U z
    else []

theorem localPredecessors_spec (P : Spec l d) (hd : 3*q l d≤d+1)
    (T Y : Mask (Pos l d m)) (C : CoreOnly T) :
    Y∈localPredecessors P T ↔ CoreOnly Y ∧
      ∃ k : Fin (period l d), back P Y=rotated T (period l d-k.val) := by
  simp only [localPredecessors,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨k,F⟩
    let U := rotated T (period l d-k.val)
    change Y∈(if !U (.long 0) && U (.short 0)==U (.short (dup l d)) then _ else []) at F
    split at F
    next H =>
      have A : bothPhase U 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at H
        simpa [bothPhase,turn_zero] using H
      obtain ⟨a,_,b,_,rfl⟩ := by simpa only [List.mem_flatMap,List.mem_map] using F
      let E := ordinaryFiberEquiv P hd U (show CoreOnly U from C) A
      exact ⟨(E.invFun (a,b)).prop.1,k,(E.invFun (a,b)).prop.2⟩
    next _ => exact (List.not_mem_nil F).elim
  · rintro ⟨YC,k,F⟩
    refine ⟨k,?_⟩
    let U := rotated T (period l d-k.val)
    have A : bothPhase U 0 := by rw [show U=back P Y from F.symm]; exact phase_b_after_core P Y YC
    have h : ((!U (.long 0)) && (U (.short 0)==U (.short (dup l d))))=true := by
      simpa [bothPhase,turn_zero] using A
    change Y∈(if !U (.long 0) && U (.short 0)==U (.short (dup l d)) then _ else [])
    rw [if_pos h]
    simp only [List.mem_flatMap,List.mem_map]
    let E := ordinaryFiberEquiv P hd U (show CoreOnly U from C) A
    refine ⟨Y (.long 0),by cases Y (.long 0) <;> simp,Y (freeShort l d m),
      by cases Y (freeShort l d m) <;> simp,?_⟩
    exact congrArg Subtype.val (E.left_inv ⟨Y,YC,F⟩)


private def rowList (l d m : Nat) : List (Pos l d m) :=
  (List.finRange (l+1)).map Pos.long ++ (List.finRange (d+1)).map Pos.short ++
  (List.finRange m).map Pos.chain ++ [.finish,.dead]

private theorem rowList_covers (x : Pos l d m) : x∈rowList l d m := by
  cases x <;> simp [rowList]

def maskEqual (X Y : Mask (Pos l d m)) : Bool :=
  (rowList l d m).all (fun x => X x==Y x)

theorem maskEqual_spec (X Y : Mask (Pos l d m)) : maskEqual X Y=true ↔ X=Y := by
  constructor
  · intro H
    exact funext (fun x => beq_iff_eq.1 (List.all_eq_true.1 H x (rowList_covers x)))
  · rintro rfl
    simp [maskEqual]

def gateSeedBit (T : Mask (Pos l d m)) : Bool :=
  maskEqual T emptyMask ||
  (List.finRange (period l d)).any (fun k => maskEqual T (rotated (single (.long 0)) k.val))

theorem gateSeedBit_spec (T : Mask (Pos l d m)) : gateSeedBit T=true ↔ GateSeed T := by
  simp [gateSeedBit,GateSeed,maskEqual_spec,List.any_eq_true]

def gateDepthBit (P : Spec l d) (m : Nat) : Nat → Mask (Pos l d m) → Bool
  | 0,T => gateSeedBit T
  | n+1,T => gateSeedBit T || (localPredecessors P T).any (gateDepthBit P m n)

theorem gateDepthBit_spec (P : Spec l d) (hd : 3*q l d≤d+1) (n : Nat)
    (T : Mask (Pos l d m)) (C : CoreOnly T) :
    gateDepthBit P m n T=true ↔ GateDepth P m n T := by
  induction n generalizing T with
  | zero => exact gateSeedBit_spec T
  | succ n ih =>
    change (gateSeedBit T || (localPredecessors P T).any (gateDepthBit P m n))=true ↔ _
    rw [Bool.or_eq_true,gateSeedBit_spec]
    change GateSeed T ∨ _ ↔ GateSeed T ∨ _
    apply or_congr Iff.rfl
    rw [List.any_eq_true]
    constructor
    · rintro ⟨Y,Ymem,G⟩
      obtain ⟨YC,k,F⟩ := (localPredecessors_spec P hd T Y C).1 Ymem
      exact ⟨k,Y,YC,F,(ih Y YC).1 G⟩
    · rintro ⟨k,Y,YC,F,G⟩
      exact ⟨Y,(localPredecessors_spec P hd T Y C).2 ⟨YC,k,F⟩,(ih Y YC).2 G⟩

private theorem gateDepth_succ (P : Spec l d) (m : Nat) (n : Nat) (T : Mask (Pos l d m)) :
    GateDepth P m n T → GateDepth P m (n+1) T := by
  induction n generalizing T with
  | zero => exact Or.inl
  | succ n ih =>
    rintro (S|⟨k,Y,YC,E,R⟩)
    · exact Or.inl S
    · exact Or.inr ⟨k,Y,YC,E,ih Y R⟩

theorem gateDepth_mono (P : Spec l d) (m : Nat) {a b : Nat}
    (H : a≤b) (T : Mask (Pos l d m)) :
    GateDepth P m a T → GateDepth P m b T := by
  induction H with
  | refl => exact id
  | @step b h ih => exact fun G => gateDepth_succ P m b T (ih G)

/-- A bounded, executable reachability criterion for all instances of the
one-exit, one-short-cycle model, without assumptions on q or the permutation.
The bound is explicit and intentionally conservative. -/
theorem mixed_exact_depth_test (P : Spec l d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) :
    gateDepthBit P m (2^((l+1)+(d+1)+m+2)) T=true ↔ Hit P m T := by
  classical
  rw [gateDepthBit_spec P hd _ T C]
  constructor
  · exact gate_depth_sound P m _ T
  · intro H
    obtain ⟨w,W,L⟩ := reverse_short_word (machine P m) T H
    have N : w≠[] := by
      rintro rfl
      have F := congrFun W (.finish : Pos l d m)
      change true=T .finish at F
      rw [C.1] at F
      contradiction
    have E : Fintype.card (Pos l d m)=(l+1)+(d+1)+m+2 := by
      rw [Fintype.card_congr (posEquiv l d m)]
      simp
      omega
    rw [E] at L
    obtain ⟨b,B,R⟩ := gateDepth_complete P m w N
    exact gateDepth_mono P m (by omega) T (W ▸ R)

end ReversalFormal.GeneralGates
