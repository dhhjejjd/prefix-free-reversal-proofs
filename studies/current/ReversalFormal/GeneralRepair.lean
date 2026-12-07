import ReversalFormal.GeneralGateInverse

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj turn_start)
open ReversalFormal.ExitObstructions (occupied mem_occupied fromOccupied occupied_fromOccupied)
open ReversalFormal.TopBand (bitCount)

theorem turn_plus_comm (j : Fin (d+1)) (a b : Nat) : turn (turn j a) b=turn (turn j b) a := by
  rw [turn_add,turn_add]
  exact congrArg (turn j) (Nat.add_comm a b)

theorem dup_rot_ne (hd : 3*q l d≤d+1) (j : S d) : turn j (q l d)≠j := by
  have E := (basic_distinct hd).1
  intro J
  apply E
  have Z : turn (dup l d) j.val=turn (0:S d) j.val := by
    rw [turn_plus_comm 0 (q l d) j.val,turn_start,J]
  exact turn_inj _ Z

theorem coreGate_duplicate (P : Spec l d) (hd : 3*q l d≤d+1)
    {k : Nat} (hk : k≤Nat.lcm (l+1) (d+1)) (j : S d) (sj : turn 0 k=j) :
    coreGate (m:=m) P k (.short j)=coreGate P k (.short (turn j (q l d))) := by
  rw [coreGate_short P hk,coreGate_short P hk]
  have e : turn (dup l d) k=turn j (q l d) := by rw [turn_plus_comm,sj]
  rw [e,sj]
  simp

noncomputable def selected (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) : Finset (Pos l d m) := by
  classical exact ((occupied T).filter (Retained h (turn j (q l d)))).image (coreGate P k)

noncomputable def repair (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) : Mask (Pos l d m) := by
  classical exact fromOccupied (selected P k h j T)

@[simp] theorem repair_mem_iff (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (z : Pos l d m) :
    repair P k h j T z=true ↔
      ∃ x, T x=true ∧ Retained h (turn j (q l d)) x ∧ coreGate P k x=z := by
  classical simp [repair,fromOccupied,selected,Finset.mem_image,Finset.mem_filter,and_assoc]

theorem repair_coreOnly (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j) :
    CoreOnly (repair P k h j T) := by
  constructor
  · by_contra! J
    have b : repair P k h j T .finish=true := Bool.eq_true_of_not_eq_false J
    obtain ⟨u,_,R,E⟩ := (repair_mem_iff P k h j T .finish).1 b
    exact (retained_coreGate_core P h j u hk lh sj R).1 E
  · by_contra! J
    have b : repair P k h j T .dead=true := Bool.eq_true_of_not_eq_false J
    obtain ⟨u,_,R,E⟩ := (repair_mem_iff P k h j T .dead).1 b
    exact (retained_coreGate_core P h j u hk lh sj R).2 E

theorem repair_read (P : Spec l d) (hd : 3*q l d≤d+1) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (x : Pos l d m) (R : Retained h (turn j (q l d)) x) :
    repair P k h j T (coreGate P k x)=T x := by
  have B : repair P k h j T (coreGate P k x)=true ↔ T x=true := by
    rw [repair_mem_iff]
    constructor
    · rintro ⟨u,TU,UR,EU⟩
      rwa [retained_coreGate_inj P hd h j hk lh sj u x UR R EU] at TU
    · exact fun J => ⟨x,J,R,rfl⟩
  exact Bool.eq_iff_iff.2 B

theorem coreOnly_play (P : Spec l d) (w : Word) (X : Mask (Pos l d m))
    (H : CoreOnly X) : CoreOnly (play (machine P m) X w) := by
  induction w generalizing X with
  | nil => exact H
  | cons a w ih => exact ih _ (core_pre P a H)

def BackStep (P : Spec l d) (T X : Mask (Pos l d m)) : Prop :=
  ∃ w, play (machine P m) X w=T

theorem BackStep.hit (P : Spec l d) {T X : Mask (Pos l d m)} (e : BackStep P T X)
    (H : Hit P m X) : Hit P m T := by
  obtain ⟨w,W⟩ := e
  exact W ▸ H.more w

theorem BackStep.trans (P : Spec l d) {T X Y : Mask (Pos l d m)}
    (a : BackStep P T X) (b : BackStep P X Y) : BackStep P T Y := by
  obtain ⟨u,U⟩ := a
  obtain ⟨v,V⟩ := b
  exact ⟨v++u,by rw [play_append,V,U]⟩

theorem repair_actual (P : Spec l d) (hd : 3*q l d≤d+1) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (Tc : CoreOnly T) (hole : T (.long h)=false)
    (eq : T (.short j)=T (.short (turn j (q l d)))) :
    BackStep P T (repair P k h j T) := by
  classical
  let X := repair P k h j T
  let w := (ReversalFormal.CoprimeThree.pp k ++ ReversalFormal.CoprimeThree.bb) ++
    ReversalFormal.CoprimeThree.pp (Nat.lcm (l+1) (d+1)-k)
  have Xc : CoreOnly X := repair_coreOnly P k h j T hk lh sj
  have wt := coreOnly_play P w X Xc
  refine ⟨w,?_⟩
  funext z
  by_cases H : Core z
  · have exec := coreGate_word P z H k hk X Xc.1 Xc.2
    change play (machine P m) X w z=X (coreGate P k z) at exec
    rw [exec]
    by_cases zg : z=.long h
    · rw [zg,coreGate_long P hk,lh,if_pos rfl,hole]
      exact Xc.1
    by_cases zd : z=.short (turn j (q l d))
    · rw [zd,←coreGate_duplicate P hd hk j sj,←eq]
      exact repair_read P hd k h j T hk lh sj (.short j)
        ⟨by simp [Core],by simp,fun E => dup_rot_ne hd j (Pos.short.inj E).symm⟩
    exact repair_read P hd k h j T hk lh sj z ⟨H,zg,zd⟩
  · rcases not_and_or.1 (show ¬(z≠.finish ∧ z≠.dead) from H) with a|b
    · rw [not_not] at a
      rw [a,wt.1,Tc.1]
    · rw [not_not] at b
      rw [b,wt.2,Tc.2]

noncomputable def totalWeight (T : Mask (Pos l d m)) : ℕ := (occupied T).card

theorem repair_weight (P : Spec l d) (hd : 3*q l d≤d+1) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (hk : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (Tc : CoreOnly T) (hole : T (.long h)=false)
    (tie : T (.short j)=T (.short (turn j (q l d)))) :
    totalWeight (repair P k h j T)+bitCount (T (.short j))=totalWeight T := by
  classical
  let U := (occupied T).filter (Retained h (turn j (q l d)))
  let dS : Pos l d m := .short (turn j (q l d))
  have eq : U=(occupied T).erase dS := by
    ext x
    simp only [U,Finset.mem_filter,Finset.mem_erase,mem_occupied]
    constructor
    · exact fun ⟨tx,rx⟩ => ⟨rx.2.2,tx⟩
    · rintro ⟨xd,tx⟩
      refine ⟨tx,⟨⟨?_,?_⟩,?_,xd⟩⟩
      · intro E; rw [E,Tc.1] at tx; contradiction
      · intro E; rw [E,Tc.2] at tx; contradiction
      · intro E; rw [E,hole] at tx; contradiction
  have card : (selected P k h j T).card=U.card := by
    unfold selected
    apply Finset.card_image_of_injOn
    intro x hx y hy
    exact retained_coreGate_inj P hd h j hk lh sj x y
      (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  unfold totalWeight repair
  rw [occupied_fromOccupied,card,eq,tie]
  change ((occupied T).erase dS).card+bitCount (T dS)=(occupied T).card
  cases E : T dS with
  | false =>
    have no : dS∉occupied T := by simp [E]
    simp [Finset.erase_eq_of_notMem no,E,bitCount]
  | true =>
    have yes : dS∈occupied T := mem_occupied.2 E
    have pos := Finset.card_pos.2 ⟨dS,yes⟩
    rw [Finset.card_erase_of_mem yes]
    simp only [E,bitCount,ite_true]
    omega

end ReversalFormal.GeneralGates
