import ReversalFormal.TopBandArithmetic

namespace ReversalFormal.TopBand

private theorem four_times_add_eleven (r : Nat) (hr : 5 ≤ r) : 4*r+11 ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 5 ≤ r
    · have p := ih h
      rw [pow_succ]
      omega
    · have e : r=4 := by omega
      subst r
      decide

theorem witness_budget_eleven (k r : Nat) (hk : 17 ≤ k) (hb : 2^r ≤ k+11) :
    4*r ≤ k := by
  by_cases h : 5 ≤ r
  · have p := four_times_add_eleven r h
    omega
  · omega

theorem extra_orbit_above_eleven (k r : Nat) (hk : 17 ≤ k) (hr : 4 ≤ r)
    (hb : 2^r ≤ k+11) : k+11 < 2^r + (k-r) := by
  have hpow : r+12 ≤ 2^r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h : 4 ≤ r
      · have e := ih h
        rw [pow_succ]
        omega
      · have e : r=3 := by omega
        subst r
        decide
  have p := witness_budget_eleven k r hk hb
  omega

def CycleBits (m : Nat) := Fin m → Bool

def onList (xs : List Nat) (i : Fin m) : Bool := decide (i.val ∈ xs)

def clockwise (h : 0 < m) (s : Nat) (i : Fin m) : Fin m :=
  ⟨(i.val+s)%m,Nat.mod_lt _ h⟩

def ValidBits (h : 0 < m) (s t : Nat) (S : CycleBits m) : Prop :=
  ∀ i : Fin m, S i = true → S (clockwise h s i) ≠ S (clockwise h t i)

def validBitsDecision (h : 0 < m) (s t : Nat) (S : CycleBits m) :
    Decidable (ValidBits h s t S) := by
  let P (i : Fin m) : Prop := S i = true → S (clockwise h s i) ≠ S (clockwise h t i)
  letI : DecidablePred P := fun i => inferInstanceAs
    (Decidable (S i = true → S (clockwise h s i) ≠ S (clockwise h t i)))
  exact Nat.decidableForallFin P

theorem verifiedBits (h : 0 < m) (s t : Nat) (S : CycleBits m)
    (ok : @decide _ (validBitsDecision h s t S) = true) : ValidBits h s t S :=
  @of_decide_eq_true _ (validBitsDecision h s t S) ok

theorem extra_six : ValidBits (m:=6) (by decide) 1 2 (onList [0,1,3,4]) := verifiedBits _ _ _ _ rfl

theorem extra_eighteen : ValidBits (m:=18) (by decide) 1 8
    (onList [0,1,2,10,4,5,6,14]) := verifiedBits _ _ _ _ rfl

theorem extra_twenty : ValidBits (m:=20) (by decide) 1 9
    (onList [0,1,2,11,4,5,6,15]) := verifiedBits _ _ _ _ rfl

theorem extra_two_intervals_eighteen :
    ValidBits (m:=18) (by decide) 1 14 (fun i => decide (i.val%2=0)) := verifiedBits _ _ _ _ rfl

theorem clockwise_comm (h : 0 < m) (i : Fin m) (a b : Nat) :
    clockwise h a (clockwise h b i) = clockwise h b (clockwise h a i) := by
  apply Fin.ext
  change ((i.val+b)%m+a)%m = ((i.val+a)%m+b)%m
  rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_right_comm]

theorem valid_rotate (h : 0 < m) (s t j : Nat) (S : CycleBits m)
    (hv : ValidBits h s t S) : ValidBits h s t (fun i => S (clockwise h j i)) := by
  intro x hx
  change S (clockwise h j (clockwise h s x)) ≠ S (clockwise h j (clockwise h t x))
  rw [clockwise_comm h x j s,clockwise_comm h x j t]
  exact hv _ hx

theorem eighteenth_extra_pair :
    ∃ A B : CycleBits 18, ValidBits (by decide) 1 8 A ∧
      ValidBits (by decide) 1 8 B ∧ A ≠ B := by
  let A : CycleBits 18 := onList [0,1,2,10,4,5,6,14]
  refine ⟨A,fun i => A (clockwise (by decide) 1 i),extra_eighteen,
    valid_rotate _ 1 8 1 A extra_eighteen,?_⟩
  intro e
  have h := congrFun e (2 : Fin 18)
  change true = false at h
  contradiction

theorem eighteenth_parity_pair :
    ∃ A B : CycleBits 18, ValidBits (by decide) 1 14 A ∧
      ValidBits (by decide) 1 14 B ∧ A ≠ B := by
  let A : CycleBits 18 := fun i => decide (i.val%2=0)
  refine ⟨A,fun i => A (clockwise (by decide) 1 i),extra_two_intervals_eighteen,
    valid_rotate _ 1 14 1 A extra_two_intervals_eighteen,?_⟩
  intro e
  have h := congrFun e (0 : Fin 18)
  change true = false at h
  contradiction

/-- The arithmetic consequence of partitioning a cyclic mask into repeated
blocks of length p. The orbit-to-block bridge is a separate obligation. -/
def RepeatedWeight (l w p : Nat) : Prop :=
  ∃ copies active, 0 < copies ∧ 0 < active ∧ active < p ∧
    l = copies*p ∧ w = copies*active

theorem weight_two_unique (l a b : Nat)
    (ha : RepeatedWeight l a 2) (hb : RepeatedWeight l b 2) : a=b := by
  obtain ⟨x,i,_,hi,hi',hl,rfl⟩ := ha
  obtain ⟨y,j,_,hj,hj',hl',rfl⟩ := hb
  have ei : i=1 := by omega
  have ej : j=1 := by omega
  subst i j
  simp
  omega

theorem weight_two_four_separation (l a b : Nat) (hl : 13 ≤ l)
    (ha : RepeatedWeight l a 2) (hb : RepeatedWeight l b 4) (hne : a≠b) :
    a+4 ≤ b ∨ b+4 ≤ a := by
  obtain ⟨x,i,_,hi,hi',hxl,rfl⟩ := ha
  obtain ⟨y,j,_,hj,hj',hyl,rfl⟩ := hb
  have ei : i=1 := by omega
  subst i
  have ej : j=1 ∨ j=2 ∨ j=3 := by omega
  rcases ej with e|e|e <;> subst j <;> simp_all <;> omega

/-- Two newly missing long orbits on different weights within a three-weight
window contribute at least seven when the circumference is prime to 3. -/
theorem close_weights_orbit_budget (l a b p q : Nat) (hl : 13 ≤ l)
    (h3 : ¬ 3 ∣ l) (hne : a≠b) (hnear : a ≤ b+2 ∧ b ≤ a+2)
    (ha : RepeatedWeight l a p) (hb : RepeatedWeight l b q) :
    7 ≤ p+q := by
  have p2 : 2 ≤ p := by obtain ⟨_,i,_,hi,hit,_,_⟩ := ha; omega
  have q2 : 2 ≤ q := by obtain ⟨_,i,_,hi,hit,_,_⟩ := hb; omega
  have p3 : p ≠ 3 := by
    rintro rfl
    obtain ⟨c,_,_,_,_,h,_⟩ := ha
    exact h3 ⟨c,by rw [h,Nat.mul_comm]⟩
  have q3 : q ≠ 3 := by
    rintro rfl
    obtain ⟨c,_,_,_,_,h,_⟩ := hb
    exact h3 ⟨c,by rw [h,Nat.mul_comm]⟩
  by_contra! h
  have cases' : (p=2 ∧ q=2) ∨ (p=2 ∧ q=4) ∨ (p=4 ∧ q=2) := by omega
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hne (weight_two_unique l a b ha hb)
  · have e := weight_two_four_separation l a b hl ha hb hne
    omega
  · have e := weight_two_four_separation l b a hl hb ha hne.symm
    omega

def bitCount (x : Bool) : Nat := if x then 1 else 0

/-- Local arithmetic for r=3 when both distinct short-input fibers read
long bits. A separate DFA bridge must verify the corresponding fibers. -/
theorem capped_weight_local (kept : Nat) (a b shortIn shortRead : Bool)
    (h : shortRead = true → shortIn = true) :
    kept + bitCount shortRead + bitCount (a || b) ≤
      kept + bitCount a + bitCount b + bitCount shortIn := by
  cases a <;> cases b <;> cases shortIn <;> cases shortRead <;> simp_all [bitCount]

end ReversalFormal.TopBand
