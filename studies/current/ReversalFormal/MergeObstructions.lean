import ReversalFormal.ExitCycleBudget

namespace ReversalFormal
namespace ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def cycleSites (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Finset (F.CoreState D) := by
  classical exact Finset.univ.filter (· ∈ PairOrbits.Points p h)

@[simp] theorem mem_cycleSites (p : Equiv.Perm (F.CoreState D)) (h x : F.CoreState D) :
    x ∈ cycleSites D F p h ↔ x ∈ PairOrbits.Points p h := by
  classical simp [cycleSites]

theorem cycleSites_card (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    (cycleSites D F p h).card = Nat.card (PairOrbits.Points p h) := by
  classical
  letI : Fintype (PairOrbits.Points p h) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype (cycleSites D F p h) (mem_cycleSites D F p h)).symm

theorem merge_not_exit (b : Bool) {h x y : F.CoreState D} (he : exits D F b={h})
    (hne : x≠y) (hm : D.step x.val b=D.step y.val b) :
    x≠h ∧ y≠h := by
  classical
  have both : x ∈ exits D F b ↔ y ∈ exits D F b := by
    simp [exits,hm]
  rw [he,Finset.mem_singleton,Finset.mem_singleton] at both
  exact ⟨fun e => hne (e.trans (both.mp e).symm),
    fun e => hne ((both.mpr e).trans e.symm)⟩

theorem ordinary_gate_exit_and_merge (a : Bool) (p : Equiv.Perm (F.CoreState D))
    {h x y : F.CoreState D} (he : h∈exits D F (!a))
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (j : Nat) (Y : Mask Q) (hf : Y F.acceptState=false) (hz : Y F.sink=false)
    {X : Mask (F.CoreState D)}
    (e : X = fun z => F.coreRead D (pre D (!a) Y) ((p^j) z)) :
    X ((p^(-(j : ℤ))) h)=false ∧
    X ((p^(-(j : ℤ))) x)=X ((p^(-(j : ℤ))) y) := by
  constructor
  · rw [e]
    change pre D (!a) Y ((p^j) ((p^(-(j : ℤ))) h)).val = false
    rw [inverse_shift]
    exact F.pre_exit D (!a) Y hf hz h.val (by classical simpa [exits] using he)
  · rw [e]
    change pre D (!a) Y ((p^j) ((p^(-(j : ℤ))) x)).val =
      pre D (!a) Y ((p^j) ((p^(-(j : ℤ))) y)).val
    rw [inverse_shift,inverse_shift]
    exact pre_merger D (!a) Y hm

theorem ordinary_representation_for_heavy_hit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h : F.CoreState D)
    (he : exits D F (!a) = {h}) {X : Mask (F.CoreState D)}
    (hit : F.CoreHit D X) (hh : 1 < (occupied X).card) :
    ∃ (Y : Reached D) (j : Nat),
      Y.val F.acceptState=false ∧ Y.val F.sink=false ∧
      X = fun z => F.coreRead D (pre D (!a) Y.val) ((p^j) z) := by
  classical
  rcases hit_from_last_gate D F a p hp hit with e|⟨j,e⟩|H
  · simp [e,occupied] at hh
  · have jh := Finset.card_le_card (seed_subset_exits D F (!a))
    rw [he,Finset.card_singleton] at jh
    rw [e,occupied_card_comp_perm] at hh
    omega
  · exact H

/-- For a crossing merger, a heavy reachable mask supported on the exit
cycle with exactly two holes must put those holes in one particular pair orbit. -/
theorem cross_merge_pair (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x ∈ PairOrbits.Points p h) (hy : y ∉ PairOrbits.Points p h)
    (S : Finset (F.CoreState D)) (hS : S ⊆ cycleSites D F p h) (h2 : S.card=2)
    (hl : 13 ≤ Nat.card (PairOrbits.Points p h))
    (hit : F.CoreHit D (fromOccupied (cycleSites D F p h \ S))) :
    S ∈ PairOrbits.Pairs p h x := by
  classical
  have hh : 1 < (occupied (fromOccupied (cycleSites D F p h \ S))).card := by
    rw [occupied_fromOccupied,Finset.card_sdiff_of_subset hS, cycleSites_card,h2]
    omega
  obtain ⟨Y,j,hf,hz,e⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit hh
  obtain ⟨h0,hxy⟩ := ordinary_gate_exit_and_merge D F a p (h:=h) (by simp [he]) hm j Y.val hf hz e
  let u := (p^(-(j : ℤ))) h
  let v := (p^(-(j : ℤ))) x
  let w := (p^(-(j : ℤ))) y
  have hu : u ∈ PairOrbits.Points p h := ⟨-(j:ℤ),rfl⟩
  have hv : v ∈ PairOrbits.Points p h := (PairOrbits.points_shift_iff p h x _).2 hx
  have hw : w ∉ PairOrbits.Points p h := fun H => hy ((PairOrbits.points_shift_iff p h y _).1 H)
  have hu' : u∈S := by
    change decide (u ∈ cycleSites D F p h \ S)=false at h0
    have t : u∈cycleSites D F p h := (mem_cycleSites D F p h _).2 hu
    simpa [Finset.mem_sdiff,t] using h0
  have hw' : fromOccupied (cycleSites D F p h \ S) w=false := by
    simp [fromOccupied,Finset.mem_sdiff,hw]
  have hv' : v∈S := by
    change fromOccupied (cycleSites D F p h \ S) v =
      fromOccupied (cycleSites D F p h \ S) w at hxy
    rw [hw'] at hxy
    have t : v∈cycleSites D F p h := (mem_cycleSites D F p h _).2 hv
    simpa [fromOccupied,Finset.mem_sdiff,t] using hxy
  have nx : h≠x := (merge_not_exit D F (!a) he hne hm).1.symm
  have uv : u≠v := fun e => nx ((p^(-(j : ℤ))).injective e)
  have sub : ({u,v} : Finset (F.CoreState D)) ⊆ S := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hu' hv'
  have hc : ({u,v} : Finset (F.CoreState D)).card = 2 := Finset.card_pair uv
  have eqS : ({u,v} : Finset (F.CoreState D))=S :=
    Finset.eq_of_subset_of_card_le sub (h2.trans hc.symm).le
  exact ⟨-(j:ℤ),eqS⟩

private theorem pair_cycle_budget (l : Nat) (hl : 13 ≤ l) : 3*l+11 < l.choose 2 := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases H : 13≤l
    · have E := ih H
      rw [Nat.choose_succ_succ]
      change 3*(l+1)+11 < l.choose 1 + l.choose 2
      rw [Nat.choose_one_right]
      omega
    · have e : l=12 := by omega
      subst l
      decide

theorem cross_merge_exceeds_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x ∈ PairOrbits.Points p h) (hy : y ∉ PairOrbits.Points p h)
    (hl : 13 ≤ Nat.card (PairOrbits.Points p h))
    (hk : Nat.card (F.CoreState D) ≤ 2*Nat.card (PairOrbits.Points p h)) :
    Nat.card (F.CoreState D)+11 < F.deficit D := by
  classical
  let O := PairOrbits.Pairs p h x
  let C := cycleSites D F p h
  let U := C.powersetCard 2
  let V := U.filter (fun s => s∉O)
  let W := U.filter (fun s => s∈O)
  have hU : U.card = (Nat.card (PairOrbits.Points p h)).choose 2 := by
    rw [Finset.card_powersetCard,cycleSites_card]
  have hsplit : W.card+V.card=U.card :=
    Finset.card_filter_add_card_filter_not (s:=U) (fun s => s∈O)
  let w (s : ↥W) : O := ⟨s.val,(Finset.mem_filter.1 s.prop).2⟩
  have winj : Function.Injective w := fun s t e =>
    Subtype.ext (congrArg (fun z : O => z.val) e)
  have hW := Nat.card_le_card_of_injective w winj
  have hCW : Nat.card ↥W = W.card := by simp
  rw [hCW] at hW
  have hpairs := PairOrbits.pair_same_cycle_sharp p h x hx
  have hv : Nat.card (F.CoreState D)+11 < V.card := by
    have H := pair_cycle_budget _ hl
    change Nat.card O ≤ Nat.card (PairOrbits.Points p h) at hpairs
    omega
  have miss (s : ↥V) : ¬ F.CoreHit D (fromOccupied (C \ s.val)) := by
    intro e
    obtain ⟨hs,hs2⟩ := Finset.mem_powersetCard.1 (Finset.mem_filter.1 s.prop).1
    exact (Finset.mem_filter.1 s.prop).2
      (cross_merge_pair D F a p hp h x y he hne hm hx hy s.val hs hs2 hl e)
  let f (s : ↥V) : F.Missing D := ⟨fromOccupied (C \ s.val),miss s⟩
  have finj : Function.Injective f := by
    intro s t e
    have c := congrArg (fun z : F.Missing D => occupied z.val) e
    change occupied (fromOccupied (C \ s.val)) = occupied (fromOccupied (C \ t.val)) at c
    simp only [occupied_fromOccupied] at c
    have hs := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 s.prop).1).1
    have ht := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 t.prop).1).1
    apply Subtype.ext
    apply Finset.ext
    intro z
    by_cases hz : z∈C
    · have ce := congrArg (fun L : Finset (F.CoreState D) => z∈L) c
      simpa [Finset.mem_sdiff,hz] using not_congr (Iff.of_eq ce)
    · exact ⟨fun h => (hz (hs h)).elim,fun h => (hz (ht h)).elim⟩
  have H := Nat.card_le_card_of_injective f finj
  have hc : Nat.card ↥V = V.card := by simp
  rw [hc] at H
  exact hv.trans_le H

theorem no_cross_merge_of_small_deficit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    {x y : F.CoreState D} (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a)) :
    x∈PairOrbits.Points p h ↔ y∈PairOrbits.Points p h := by
  classical
  obtain ⟨hl,HB⟩ := exit_cycle_length_and_budget D F a p hp h he hk hd
  let k := Nat.card (F.CoreState D)
  let r := Nat.card {x // x∉PairOrbits.Points p h}
  have H := TopBand.witness_budget_eleven k r hk (HB.trans hd)
  have heq : Nat.card (PairOrbits.Points p h) + r = k := by
    have e := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rwa [Nat.card_sum] at e
  have hk' : k≤2*Nat.card (PairOrbits.Points p h) := by omega
  constructor
  · intro hx
    by_contra hy
    exact (not_lt_of_ge hd) (cross_merge_exceeds_budget D F a p hp h x y he hne hm hx hy hl hk')
  · intro hy
    by_contra hx
    exact (not_lt_of_ge hd) (cross_merge_exceeds_budget D F a p hp h y x he hne.symm hm.symm hy hx hl hk')

end ExitObstructions
end ReversalFormal
