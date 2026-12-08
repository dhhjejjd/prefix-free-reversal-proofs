import ReversalFormal.UniformMatchingMoment
import ReversalFormal.DistanceMatchingSplit

namespace GuardedOverlapExistence
open scoped BigOperators
open SelectorCollisionRepair DistanceMatchingSplit UniformMatchingMoment

def minWidth : ℕ := 100000000000000000
def ambient (w : ℕ) : ℕ := (5*w+1)/2
def eta : ℚ := 1/1000
def q : ℚ := 1+eta

theorem q_pos : 0<q := by norm_num [q,eta]
theorem q_one : 1≤q := by norm_num [q,eta]
theorem eta_pos : 0<eta := by norm_num [eta]

def charge (m : ℕ) := 801*(m/5000)+5000

theorem base_block : (1+eta*(2/5:ℚ)^2)^5000≤q^801 := by
  decide +kernel

theorem moment_charge (p : ℚ) (hp : 0≤p) (pmax : p≤2/5) (m : ℕ) :
    (1+eta*p^2)^m≤q^(charge m) := by
  let b : ℚ := 1+eta*(2/5:ℚ)^2
  have hl : 0≤1+eta*p^2 := add_nonneg zero_le_one (mul_nonneg eta_pos.le (by positivity))
  have hb : 0≤b := by norm_num [b,eta]
  have bb : b≤q := by norm_num [b,q,eta]
  have hp2 : p^2≤(2/5:ℚ)^2 := pow_le_pow_left₀ hp pmax 2
  have bm : 1+eta*p^2≤b := by
    dsimp [b]
    have := mul_le_mul_of_nonneg_left hp2 eta_pos.le
    linarith
  have e : 5000*(m/5000)+m%5000=m := by omega
  calc
    (1+eta*p^2)^m ≤ b^m := pow_le_pow_left₀ hl bm _
    _ = (b^5000)^(m/5000)*b^(m%5000) := by rw [←pow_mul,←pow_add,e]
    _ ≤ (q^801)^(m/5000)*q^5000 := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (pow_nonneg hb _) base_block _
      · exact (pow_le_pow_left₀ hb bb _).trans (pow_le_pow_right₀ q_one (by omega))
      · positivity
      · exact pow_nonneg (pow_nonneg q_pos.le _) _
    _ = q^(charge m) := by rw [←pow_mul,←pow_add,charge]

theorem enough_tail (w : ℕ) (hw : minWidth≤w) : (2*(ambient w):ℚ)<q^(w/20000) := by
  let k := w/20000
  let n := ambient w
  have kh : 5000000000000≤k := by dsimp [minWidth,k] at *; omega
  have wn : n≤120000*k := by dsimp [n,ambient,k] at *; omega
  have oh : 480000000000 < k-1 := by omega
  have mul : 480000000000*k < (k-1)*k := Nat.mul_lt_mul_of_pos_right oh (by omega)
  have cmp : (4*1000000)*n < k*(k-1) := by nlinarith
  have c2 : (2:ℕ)*k.choose 2 = k*(k-1) := by
    rw [Nat.choose_two_right]
    have even : (k*(k-1))%2=0 := by
      rw [Nat.mul_mod]
      have h : k%2=0 ∨ (k-1)%2=0 := by omega
      rcases h with h|h <;> simp [h]
    omega
  have c : (2*n:ℚ) < (k.choose 2:ℚ)*eta^2 := by
    have H : 2*n*1000000 < k.choose 2 := by omega
    have M : (2:ℚ)*n*1000000 < k.choose 2 := by exact_mod_cast H
    norm_num [eta]
    linarith
  have least : (k.choose 2:ℚ)*eta^2 ≤ q^k := by
    rw [q,add_comm 1,add_pow]
    have hh : 2∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    have h := Finset.single_le_sum
      (f:=fun i => eta^i * (1:ℚ)^(k-i) * (k.choose i:ℚ))
      (fun i _ => by have := eta_pos; positivity) hh
    simpa [mul_comm] using h
  exact c.trans_le least

def badThreshold (w m : ℕ) := charge m + w/20000

theorem overlap_threshold (w m₀ m₁ : ℕ) (hw : minWidth≤w) (hm : m₀+m₁≤ambient w) :
    10000*(badThreshold w m₀+badThreshold w m₁) ≤ 4007*w := by
  unfold badThreshold charge
  unfold minWidth at hw
  unfold ambient at hm
  omega

theorem uniform_low_overlap (w : ℕ) (hw : minWidth≤w) :
    ∃ S⊆Finset.range (ambient w), S.card=w ∧
      ∀ d>0, 10000*(overlap S d).card≤4007*w := by
  classical
  let n := ambient w
  let U := Finset.range n
  let F := U.powersetCard w
  have wn : w≤n := by dsimp [n,ambient]; omega
  have np : 0<n := by dsimp [minWidth] at hw; omega
  have Fpos : (0:ℚ)<F.card := by
    dsimp [F,U]
    rw [Finset.card_powersetCard,Finset.card_range]
    exact_mod_cast Nat.choose_pos wn
  let tests := Fin n × Bool
  let ds (j : tests) := j.1.val+1
  let color (j : tests) := if j.2 then 1 else 0
  let E (j : tests) := part U (ds j) (color j)
  let endpt (j : tests) (i : ℕ) : Finset ℕ := {i,i+ds j}
  let score (S : Finset ℕ) (j : tests) : ℚ :=
    q ^ (alive (E j) (endpt j) S).card / q^(badThreshold w (E j).card)
  have bound (j : tests) : ∑ S∈F, score S j ≤ (F.card:ℚ)/q^(w/20000) := by
    have ep : 0<ds j := Nat.succ_pos _
    have hp (i : ℕ) (hi : i∈E j) : endpt j i⊆U := by
      obtain ⟨l,r⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hi).1
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact l
      · simpa using (Finset.mem_singleton.mp hk) ▸ r
    have two (i : ℕ) (_ : i∈E j) : (endpt j i).card=2 := by
      change ({i,i+ds j} : Finset ℕ).card=2
      rw [Finset.card_insert_of_notMem (by simp)]
      simp
    have hwU : w≤U.card := by simpa [U] using wn
    have hpU : 0<U.card := by simpa [U] using np
    have h := matching_moment U w hwU hpU (E j) (endpt j) hp
      (endpoint_matching U (ds j) (color j) ep) two eta eta_pos.le
    have pmax : (w:ℚ)/U.card≤2/5 := by
      rw [div_le_iff₀ (by exact_mod_cast hpU)]
      have hn : (5:ℚ)*w≤2*(U.card:ℚ) := by
        exact_mod_cast (show 5*w≤2*U.card by simp [U,n,ambient]; omega)
      linarith
    have Q := moment_charge ((w:ℚ)/U.card) (by positivity) pmax (E j).card
    have A : ∑ S∈F, q^(alive (E j) (endpt j) S).card ≤ (F.card:ℚ)*q^(charge (E j).card) :=
      h.trans (mul_le_mul_of_nonneg_left Q (by positivity)) |>.trans_eq (by simp [F])
    simp only [score,←Finset.sum_div,badThreshold,pow_add]
    rw [←div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (pow_pos q_pos _)).mpr A) (pow_nonneg q_pos.le _)
  have sm : (∑ S∈F, ∑ j : tests, score S j) < F.card := by
    rw [Finset.sum_comm]
    have L := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset tests)) => bound j)
    have e : (∑ _j : tests, (F.card:ℚ)/q^(w/20000)) =
        (2*(n:ℚ))*((F.card:ℚ)/q^(w/20000)) := by simp [tests,mul_comm]
    rw [e] at L
    refine L.trans_lt ?_
    have C : (2*(n:ℚ))<q^(w/20000) := enough_tail w hw
    rw [←mul_div_assoc,div_lt_iff₀ (pow_pos q_pos _),mul_comm (F.card:ℚ)]
    exact mul_lt_mul_of_pos_right C Fpos
  have exists_good : ∃ S∈F, (∑ j : tests, score S j)<1 := by
    by_contra! h
    have b := Finset.sum_le_sum (fun S (hs : S∈F) => h S hs)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at b
    exact (not_le_of_gt sm) b
  obtain ⟨S,hs,hS⟩ := exists_good
  obtain ⟨SU,SC⟩ := Finset.mem_powersetCard.mp hs
  refine ⟨S,SU,SC,?_⟩
  intro d hd
  by_cases dn : d≤n
  · let j : Fin n := ⟨d-1,by omega⟩
    have Dj : j.val+1=d := by dsimp [j]; omega
    have obs (b : Bool) : (part S d (if b then 1 else 0)).card < badThreshold w (part U d (if b then 1 else 0)).card := by
      let t : tests := (j,b)
      have a : alive (E t) (endpt t) S=part S d (if b then 1 else 0) := by
        ext x
        simp only [E,ds,color,endpt,t,Dj,alive,part,overlap,Finset.mem_filter]
        constructor
        · rintro ⟨⟨⟨_,_⟩,p⟩,s⟩
          exact ⟨⟨s (by simp),s (by simp)⟩,p⟩
        · rintro ⟨⟨s,s'⟩,p⟩
          refine ⟨⟨⟨SU s,SU s'⟩,p⟩,?_⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl|hy
          · exact s
          · rwa [Finset.mem_singleton.mp hy]
      have C : score S t<1 := by
        refine (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ t)).trans_lt hS
        exact div_nonneg (pow_nonneg q_pos.le _) (pow_nonneg q_pos.le _)
      dsimp only [score] at C
      rw [a,div_lt_one (pow_pos q_pos _)] at C
      by_contra! k
      have qk := pow_le_pow_right₀ q_one k
      exact (not_le_of_gt C) (by simpa [E,ds,t,color,Dj] using qk)
    have h0 := obs false
    have h1 := obs true
    simp only [Bool.false_eq_true,if_false,if_true] at h0 h1
    have totals := sum_card_parts S d
    have m := overlap_threshold w (part U d 0).card (part U d 1).card hw
      (by rw [sum_card_parts]; exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range n))
    omega
  · have e : overlap S d=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have H := Finset.mem_range.mp (SU (Finset.mem_filter.mp hi).2)
      omega
    simp [e]

end GuardedOverlapExistence
#print axioms GuardedOverlapExistence.uniform_low_overlap
