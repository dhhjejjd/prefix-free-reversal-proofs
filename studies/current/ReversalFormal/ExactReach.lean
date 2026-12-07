import ReversalFormal.Descent
import Mathlib.Data.Fintype.Card

namespace ReversalFormal.CoprimeThree
open ReversalFormal
open scoped BigOperators

def rank (T : Tape m) : Nat := weight T*(m+2)+longWeight T

theorem longWeight_le (T : Tape m) : longWeight T ≤ m+1 := by
  unfold longWeight
  calc
    (∑ x : Long m, onBit (T.long x)) ≤ ∑ _ : Long m, (1 : Nat) := by
      apply Finset.sum_le_sum
      intro x hx
      cases h : T.long x <;> simp [onBit,h]
    _ = m+1 := by simp

theorem rank_total_drop {X T : Tape m} (h : weight X+1=weight T) :
    rank X<rank T := by
  unfold rank
  rw [←h,Nat.add_mul,Nat.one_mul]
  have bound := longWeight_le X
  omega

theorem rank_long_drop {X T : Tape m} (h : weight X=weight T)
    (less : longWeight X<longWeight T) : rank X<rank T := by
  unfold rank
  rw [h]
  omega

def WordReached (P : Spec m) (T : Tape m) : Prop :=
  ∃ w, play (machine P) isFinal w=T.asMask

theorem reach_by_program (P : Spec m) {T X : Tape m} (pr : BackProgram P T X)
    (hr : WordReached P X) : WordReached P T := by
  obtain ⟨z,hz⟩:=pr
  obtain ⟨w,hw⟩:=hr
  exact ⟨w++z,by rw [play_append,hw,hz]⟩

theorem pure_sparse_reached (P : Spec m) (T : Tape m) (emptyL : ∀ x,T.long x=false)
    (no : ¬ ∃ j, T.short j=true ∧ T.short (turn j 1)=true) : WordReached P T := by
  rcases short_sparse T.short no with emp | ⟨r,one⟩
  · have eq : T.asMask=emptyMask := by
      funext q
      cases q with
      | long x => exact emptyL x
      | short x => exact emp x
      | finish => rfl
      | dead => rfl
    exact ⟨[true],(reached_empty P).trans eq.symm⟩
  · have eq : T.asMask=single (.short r) := by
      funext x
      cases x with
      | long k => simpa [Tape.asMask,single] using emptyL k
      | short i => simpa [Tape.asMask,single,Pos.short.injEq] using one i
      | finish => rfl
      | dead => rfl
    obtain ⟨w,hw⟩:=reached_short P r
    exact ⟨w,hw.trans eq.symm⟩

/-- The constructive lower direction over actual binary words. The theory
does not assume locally independent cycles; their control is select_phase. -/
theorem good_reachable (P : Spec m) (hc : (m+1)%3≠0) (T : Tape m)
    (good : Good P T.asMask) : WordReached P T := by
  have solve (n : Nat) : ∀ T : Tape m, rank T=n → Good P T.asMask → WordReached P T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T rankEq good
      classical
      by_cases double : ∃ j, T.short j=true ∧ T.short (turn j 1)=true
      · obtain ⟨j,j0,j1⟩:=double
        obtain ⟨h,hole⟩:=good_has_hole P T good
        have eq : T.short j=T.short (turn j 1) := j0.trans j1.symm
        obtain ⟨X,pr,gx,w,_⟩:=choose_repair P hc T good h j hole eq
        have w1 : weight X+1=weight T := by simpa [onBit,j0] using w
        have small : rank X<n := rankEq ▸ rank_total_drop w1
        exact reach_by_program P pr (ih _ small X rfl gx)
      · by_cases live : ∃ x,T.long x=true
        · obtain eqs | ⟨j,j0,j1⟩ := equal_short_pair T.short
          · exact False.elim (double eqs)
          · obtain ⟨L,path,b⟩:=concrete_escape P T good live
            obtain ⟨Y,pr,gy,wy,ly,sy,choice⟩:=escape_realization P hc T good j j0 j1 L path
            have bdY : boundary P Y.long := choice.elim id (fun eq => eq.symm ▸ b)
            obtain ⟨h,hole,one⟩:=bdY
            have yj : Y.short j=false := by rw [sy,j0]
            have yj' : Y.short (turn j 1)=false := by rw [sy,j1]
            obtain ⟨X,py,gx,wx,lx⟩:=
              choose_repair P hc Y gy h j hole (yj.trans yj'.symm)
            have same : weight X=weight Y := by simpa [onBit,yj] using wx
            have less : longWeight X<longWeight Y := by
              have ee : longWeight X+1=longWeight Y := by
                simpa [onBit,yj,one] using lx
              omega
            have yRank : rank Y=n := by unfold rank; rw [wy,ly]; exact rankEq
            have small : rank X<n := yRank ▸ rank_long_drop same less
            exact reach_by_program P (back_composes P pr py) (ih _ small X rfl gx)
        · have hz (x : Long m) : T.long x=false := by
            cases e : T.long x
            · rfl
            · exact False.elim (live ⟨x,e⟩)
          exact pure_sparse_reached P T hz double
  exact solve (rank T) T rfl good

theorem tape_core (T : Tape m) : CoreOnly T.asMask := ⟨rfl,rfl⟩

/-- This theorem is for the concrete arbitrary-permutation DFA, not a
finite check and not a conditional statement about a pregiven reachability
oracle. A core mask is reached iff it avoids the trap families. -/
theorem core_reach_iff (P : Spec m) (hc : (m+1)%3≠0) (T : Tape m) :
    WordReached P T ↔ Good P T.asMask := by
  constructor
  · rintro ⟨w,e⟩
    cases w with
    | nil =>
      have ex := congrFun e (.finish : Pos m)
      change true=false at ex
      contradiction
    | cons a w =>
      exact e ▸ (actual_obstruction_upper P a w).2
  · exact good_reachable P hc T

#print axioms good_reachable
#print axioms core_reach_iff

end ReversalFormal.CoprimeThree
