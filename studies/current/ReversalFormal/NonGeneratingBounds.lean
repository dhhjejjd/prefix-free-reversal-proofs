import ReversalFormal.SmallCircularCounts

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

private theorem power_bound_from (b d i h : Nat) (hb : 2 ≤ b) (hi : 1 ≤ i)
    (hl : i ≤ h) (base : d*i+12 ≤ b^i) : d*h+12 ≤ b^h := by
  induction h, hl using Nat.le_induction with
  | base => exact base
  | succ h hl ih =>
    have D : d  ≤  d*h := by
      simpa using Nat.mul_le_mul_left d (show 1 ≤ h by omega)
    calc
      d*(h+1)+12 = (d*h+12)+d := by rw [Nat.mul_succ]; omega
      _  ≤  (d*h+12)+(d*h+12) := by omega
      _  ≤  b^h+b^h := Nat.add_le_add ih ih
      _ = b^h*2 := by rw [Nat.mul_succ,Nat.mul_one]
      _  ≤  b^h*b := Nat.mul_le_mul_left _ hb
      _ = b^(h+1) := (pow_succ b h).symm

theorem coset_numeric_bound (m d h n : Nat) (hm : 13 ≤ m) (hd : 3 ≤ d)
    (hh : 2 ≤ h) (eq : d*h=m) (h3 : 3 ≤ n)
    (h5 : d=5 → 6 ≤ n) (h6 : d=6 → 4 ≤ n) (hbig : 7 ≤ d → d+1 ≤ n) :
    m+12 ≤ n^h := by
  rw [←eq]
  by_cases big : 7 ≤ d
  · have base : d*2+12 ≤ (d+1)^2 := by
      have e := Nat.mul_le_mul_left d big
      nlinarith
    exact (power_bound_from (d+1) d 2 h (by omega) (by decide) hh base).trans
      (Nat.pow_le_pow_left (hbig big) _)
  have C : d ≤ 4 ∨ d=5 ∨ d=6 := by omega
  rcases C with C|rfl|rfl
  · have he : 4 ≤ h := by
      by_contra! e
      have r := Nat.mul_le_mul C (show h ≤ 3 by omega)
      omega
    have base : d*4+12 ≤ 3^4 := by omega
    exact (power_bound_from 3 d 4 h (by decide) (by decide) he base).trans
      (Nat.pow_le_pow_left h3 _)
  · have e : 3 ≤ h := by omega
    exact (power_bound_from 6 5 3 h (by decide) (by decide) e (by decide)).trans
      (Nat.pow_le_pow_left (h5 rfl) _)
  · have e : 3 ≤ h := by omega
    exact (power_bound_from 4 6 3 h (by decide) (by decide) e (by decide)).trans
      (Nat.pow_le_pow_left (h6 rfl) _)

private theorem small_five_eq {d : Nat} (e : d=5) (u v : ZMod d) (h : u≠v) :
    6 ≤ Nat.card (CircularCuts u v) := by
  subst d
  exact at_least_six_five u v h

private theorem small_six_eq {d : Nat} (e : d=6) (u v : ZMod d)
    (hu : u≠0) (hv : v≠0) (h : u≠v) :
    4 ≤ Nat.card (CircularCuts u v) := by
  subst d
  exact at_least_four_six u v hu hv h

/-- For a proper generated subgroup, orders 3–6 need no further structural
lemmas, and larger orders need only the weaker local bound d+1. -/
theorem nonGenerating_count_from_weaker {m : Nat} [NeZero m] (s t : ZMod m)
    (hm : 13 ≤ m) (hs : s≠0) (ht : t≠0) (hne : s≠t)
    (ng : AddSubgroup.closure ({s,t} : Set (ZMod m))≠⊤)
    (localWeak : ∀ d : Nat, ∀ u v : ZMod d, 7 ≤ d → u≠0 → v≠0 → u≠v →
      AddSubgroup.closure ({u,v} : Set (ZMod d))=⊤ →
      d+1 ≤ Nat.card (CircularCuts u v)) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  classical
  let H := AddSubgroup.closure ({s,t} : Set (ZMod m))
  let d := Nat.card H
  let p : H := ⟨s,AddSubgroup.subset_closure (by simp)⟩
  let q : H := ⟨t,AddSubgroup.subset_closure (by simp)⟩
  have gen : AddSubgroup.closure ({p,q} : Set H)=⊤ := generate_inside s t
  let e := subgroupCoordinates H
  let u : ZMod d := e p
  let v : ZMod d := e q
  have up : u≠0 := fun h => hs (congrArg Subtype.val (e.injective (h.trans e.map_zero.symm)))
  have vp : v≠0 := fun h => ht (congrArg Subtype.val (e.injective (h.trans e.map_zero.symm)))
  have uv : u≠v := fun h => hne (congrArg Subtype.val (e.injective h))
  have dd : 3 ≤ d := by
    letI : Fintype H := Fintype.ofFinite _
    have p0 : p≠0 := fun h => hs (congrArg Subtype.val h)
    have q0 : q≠0 := fun h => ht (congrArg Subtype.val h)
    have pq : p≠q := fun h => hne (congrArg Subtype.val h)
    have b := Finset.card_le_univ ({p,q,0} : Finset H)
    rw [←Nat.card_eq_fintype_card] at b
    simpa [p0,q0,pq,d] using b
  letI : NeZero d := ⟨by omega⟩
  have eq : d*H.index=m := by
    simpa [d,Nat.card_eq_fintype_card,ZMod.card] using H.card_mul_index
  have hh : 2 ≤ H.index := by
    have a : H.index≠0 := by intro h; rw [h,Nat.mul_zero] at eq; omega
    have b : H.index≠1 := fun e => ng (AddSubgroup.index_eq_one.1 e)
    omega
  have L : Nat.card (CircularCuts s t) = Nat.card (CircularCuts u v) ^ H.index :=
    coordinate_coset_count H p q
  have h3 := at_least_three u v uv
  have h5 : d=5 → 6 ≤ Nat.card (CircularCuts u v) := fun e => small_five_eq e u v uv
  have h6 : d=6 → 4 ≤ Nat.card (CircularCuts u v) := fun e => small_six_eq e u v up vp uv
  have big : 7 ≤ d → d+1 ≤ Nat.card (CircularCuts u v) := fun h =>
    localWeak d u v h up vp uv (coordinates_generate H p q gen)
  rw [L]
  exact coset_numeric_bound m d H.index _ hm dd hh eq h3 h5 h6 big

end ReversalFormal.ShortestCircular
