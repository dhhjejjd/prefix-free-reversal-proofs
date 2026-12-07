import ReversalFormal.ThreeChainLocal

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.TopBand (bitCount)

def ThreeReady (T : Mask (Pos l 2 m)) (j : S 2) : Prop :=
  (m=0 → T (.short (turn j 2))=true) ∧
    (0<m → ∃ i : Fin m, i.val+1=m ∧ T (.chain i)=true)

structure ThreeQuiet (T X : Mask (Pos l 2 m)) (u : L l) (j : S 2) : Prop where
  core : CoreOnly X
  sameLong : LongSingle X u
  first : X (.short j)=false
  second : X (.short (turn j 1))=false
  weight : totalWeight X=totalWeight T
  firstChain : ∀ H : 0<m, X (.chain ⟨0,H⟩)=T (.short (turn j 2))
  nextChain : ∀ (i : Fin m) (H : i.val+1<m), X (.chain ⟨i.val+1,H⟩)=T (.chain i)

theorem three_quiet_step {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1)
    (u : L l) (j : S 2) (T : Mask (Pos l 2 m)) (Tc : CoreOnly T)
    (L1 : LongSingle T u) (a : T (.short j)=false) (b : T (.short (turn j 1))=false) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ ThreeQuiet T X u j := by
  let P := standardSpec l 2 hl
  let h := turn u 1
  have hne : h≠u := boundary_points_ne hl u
  have yne : turn h 1≠u := by
    unfold h
    rw [CoprimeThree.turn_add]
    exact long_ne_twice large u
  have H : T (.long h)=false := (L1 _).trans (decide_eq_false hne)
  have Y : T (.long (turn h 1))=false := (L1 _).trans (decide_eq_false yne)
  have q1 := three_q l h3
  have hd : 3*q l 2≤3 := by rw [q1]
  have tie : T (.short j)=T (.short (turn j (q l 2))) := by rw [q1,a,b]
  obtain ⟨k,K,lh,sj⟩ := three_phase_any h3 h j
  let X := repair P k h j T
  have K' := Nat.le_of_lt K
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc H tie,?_⟩
  refine ⟨repair_coreOnly P k h j T K' lh sj,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have E := standard_repair_long_bit hl hd K' h j lh sj T x
    change X (.long x)=_ at E
    rw [E,a]
    by_cases e : x=h
    · subst x; simp [oneAt,hne]
    · by_cases w : x=turn h 1
      · subst x; simp [oneAt,e,yne]
      · rw [if_neg e,if_neg w,L1]
  · exact (three_repair_short_head hl h3 K' h j lh sj T).trans Y
  · exact three_repair_short_dup hl h3 K' h j lh sj T
  · have W := repair_weight P hd k h j T K' lh sj Tc H tie
    rwa [a,show bitCount false=0 from rfl,Nat.add_zero] at W
  · intro M
    exact three_repair_first hl h3 M K' h j lh sj T
  · intro i I
    exact repair_chain_succ P hd K' h j lh sj T i I

/-- Carry a marked one along the fixed-point chain until it can enter
the third short-circle position. The long singleton is unchanged. -/
theorem three_wait_from_chain {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1)
    (u : L l) (j : S 2) {m : ℕ}
    (T : Mask (Pos l 2 m)) (Tc : CoreOnly T) (L1 : LongSingle T u)
    (a : T (.short j)=false) (b : T (.short (turn j 1))=false)
    (i : Fin m) (one : T (.chain i)=true) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ CoreOnly X ∧ LongSingle X u ∧
      X (.short j)=false ∧ X (.short (turn j 1))=false ∧ totalWeight X=totalWeight T ∧ ThreeReady X j := by
  let P := standardSpec l 2 hl
  have run (n : ℕ) : ∀ (T : Mask (Pos l 2 m)) (i : Fin m), m-(i.val+1)=n →
      CoreOnly T → LongSingle T u → T (.short j)=false → T (.short (turn j 1))=false →
      T (.chain i)=true → ∃ X, BackStep P T X ∧ CoreOnly X ∧ LongSingle X u ∧
      X (.short j)=false ∧ X (.short (turn j 1))=false ∧ totalWeight X=totalWeight T ∧ ThreeReady X j := by
    induction n with
    | zero =>
      intro V z sz Vc Vl a b bit
      have last : z.val+1=m := by have := z.isLt; omega
      exact ⟨V,⟨[],rfl⟩,Vc,Vl,a,b,rfl,⟨fun E => (by have := z.isLt; omega : False).elim,fun _ => ⟨z,last,bit⟩⟩⟩
    | succ n ih =>
      intro V z sz Vc Vl a b bit
      have M : z.val+1<m := by omega
      obtain ⟨Y,VY,H⟩ := three_quiet_step large hl h3 u j V Vc Vl a b
      obtain ⟨X,YX,Xc,Xl,xa,xb,wx,ready⟩ := ih Y ⟨z.val+1,M⟩ (by change m-(z.val+1+1)=n; omega)
        H.core H.sameLong H.first H.second ((H.nextChain z M).trans bit)
      exact ⟨X,VY.trans P YX,Xc,Xl,xa,xb,wx.trans H.weight,ready⟩
  exact run (m-(i.val+1)) T i rfl Tc L1 a b one

theorem three_wait_ready {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1)
    (u : L l) (j : S 2) {m : ℕ}
    (T : Mask (Pos l 2 m)) (Tc : CoreOnly T) (L1 : LongSingle T u)
    (a : T (.short j)=false) (b : T (.short (turn j 1))=false) (hi : 1<totalWeight T) :
    ∃ X, BackStep (standardSpec l 2 hl) T X ∧ CoreOnly X ∧ LongSingle X u ∧
      X (.short j)=false ∧ X (.short (turn j 1))=false ∧ totalWeight X=totalWeight T ∧ ThreeReady X j := by
  let P := standardSpec l 2 hl
  obtain ⟨s,sT⟩|⟨i,iT⟩ := total_singleton_or_off T Tc u L1 hi
  · have wT : T (.short (turn j 2))=true := by
      rcases short_three_cases j s with E|E|E
      · rw [E,a] at sT; contradiction
      · rw [E,b] at sT; contradiction
      · rwa [E] at sT
    by_cases E : m=0
    · exact ⟨T,⟨[],rfl⟩,Tc,L1,a,b,rfl,⟨fun _ => wT,fun H => (by omega : False).elim⟩⟩
    · have pos : 0<m := by omega
      obtain ⟨Y,TY,H⟩ := three_quiet_step large hl h3 u j T Tc L1 a b
      obtain ⟨X,YX,Xc,Xl,xa,xb,wx,ready⟩ := three_wait_from_chain large hl h3 u j Y
        H.core H.sameLong H.first H.second ⟨0,pos⟩ ((H.firstChain pos).trans wT)
      exact ⟨X,TY.trans P YX,Xc,Xl,xa,xb,wx.trans H.weight,ready⟩
  · exact three_wait_from_chain large hl h3 u j T Tc L1 a b i iT

end ReversalFormal.GeneralGates
