import ReversalFormal.OddCarrierWalk

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_start)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

theorem turn_ne_self_window {d : ℕ} (x : Fin (d+1)) (a : ℕ)
    (pos : 0<a) (small : a<d+1) : turn x a≠x := by
  intro J
  have E : turn (turn (0:Fin (d+1)) a) x.val=turn 0 x.val := by
    rw [turn_plus_comm,CoprimeThree.turn_start,J]
  have K := congrArg Fin.val (turn_inj _ E)
  have A : (turn (0:Fin (d+1)) a).val=a := by simp [turn,Nat.mod_eq_of_lt small]
  rw [A,Fin.val_zero] at K
  omega

theorem marked_site_off_splice {l d : ℕ} (hd : 3*q l d≤d+1) (tau1 : tau d=1)
    (s : S d) :
    s≠turn (turn s (q l d)) (offset l d) := by
  have a : 0<q l d := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases K : q l d=1
  · have D : d+1≠3 := by
      intro E
      have z : tau d=0 := by simp [tau,E]
      omega
    have qSmall : 3<d+1 := by omega
    have O : offset l d=2 := by simp [offset,K]
    rw [K,O,turn_add]
    exact (turn_ne_self_window s 3 (by decide) qSmall).symm
  · have Q : 1<q l d := by omega
    intro J
    have E : (turn (turn s (q l d)) (offset l d)).val%q l d=
        (turn s (q l d)).val%q l d := by rw [←J,short_step_same_phase]
    exact short_splice_other_phase Q _ E

/-- A marked triple 1,0,0 in the aligned phase makes a pair of adjacent
ones by moving the sole long one into the short circle, losing no weight. -/
theorem odd_switch_triple {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1) (tau1 : tau d=1)
    (h : L l) (s : S d) (ph : h.val≡s.val [MOD q l d])
    (T : Mask (Pos l d m)) (Tc : CoreOnly T) (T1 : LongSingle T (turn h 1))
    (one : T (.short s)=true) (z1 : T (.short (turn s (q l d)))=false)
    (z2 : T (.short (turn (turn s (q l d)) (q l d)))=false) :
    ∃ X, BackStep (standardSpec l d hl) T X ∧ CoreOnly X ∧ LongZero X ∧
      ShortPair X ∧ totalWeight X=totalWeight T := by
  let P := standardSpec l d hl
  let j := turn s (q l d)
  have phj : h.val≡j.val [MOD q l d] := by
    change h.val%q l d=(turn s (q l d)).val%q l d
    rw [short_step_same_phase]
    exact ph
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 phj
  have K' := Nat.le_of_lt K
  have H : T (.long h)=false := (T1 _).trans (decide_eq_false (boundary_points_ne hl h).symm)
  have Y : T (.long (turn h 1))=true := (T1 _).trans (by simp)
  have tie : T (.short j)=T (.short (turn j (q l d))) := z1.trans z2.symm
  let X := repair P k h j T
  refine ⟨X,repair_actual P hd k h j T K' lh sj Tc H tie,repair_coreOnly P k h j T K' lh sj,?_,?_,?_⟩
  · intro u
    have E := standard_repair_long_bit hl hd K' h j lh sj T u
    change X (.long u)=_ at E
    rw [E,z1,T1]
    by_cases uh : u=h
    · simp [uh]
    · by_cases uy : u=turn h 1 <;> simp [uh,uy,oneAt]
  · have nq0 : 0<q l d := Nat.gcd_pos_of_pos_left _ (by omega)
    have nq : s≠j := (turn_ne_self_window s (q l d) nq0 (by omega)).symm
    have nqq : s≠turn j (q l d) := by
      unfold j
      rw [turn_add]
      exact (turn_ne_self_window s (q l d+q l d) (by omega) (by omega)).symm
    have reg := repair_short_regular P hd K' h j lh sj T s nq nqq
      (marked_site_off_splice hd tau1 s)
    have head := repair_short_head hl hd K' h j lh sj T
    change X (.short (turn s (tau d)))=T (.short s) at reg
    change X (.short (turn j (tau d)))=T (.long (turn h 1)) at head
    refine ⟨turn s (tau d),reg.trans one,?_⟩
    rw [turn_plus_comm s (tau d) (q l d)]
    exact head.trans Y
  · have W := repair_weight P hd k h j T K' lh sj Tc H tie
    rwa [z1,show bitCount false=0 from rfl,Nat.add_zero] at W

theorem longMass_eq_occupied (T : Mask (Pos l d m)) :
    longMass T=(occupied (fun x : L l => T (.long x))).card := by
  classical
  unfold longMass occupied
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases H : T (.long i) <;> simp [H,bitCount]

theorem longMass_le_total (T : Mask (Pos l d m)) : longMass T≤totalWeight T := by
  classical
  rw [longMass_eq_occupied]
  let f : L l ↪ Pos l d m := ⟨.long,fun _ _ E => Pos.long.inj E⟩
  let A := occupied (fun x : L l => T (.long x))
  have sub : A.map f⊆occupied T := by
    intro z Z
    obtain ⟨x,X,rfl⟩ := Finset.mem_map.1 Z
    have Z := (mem_occupied (X:=fun u : L l => T (.long u)) (x:=x)).1 X
    exact (mem_occupied (X:=T)).2 Z
  have E := Finset.card_le_card sub
  rw [Finset.card_map] at E
  exact E

theorem longSingle_mass (T : Mask (Pos l d m)) (u : L l) (T1 : LongSingle T u) : longMass T=1 := by
  classical
  rw [longMass_eq_occupied]
  have E : occupied (fun x : L l => T (.long x))={u} := by
    ext z
    simp [T1 z,oneAt]
  rw [E,Finset.card_singleton]

theorem longZero_mass (T : Mask (Pos l d m)) (T0 : LongZero T) : longMass T=0 := by
  classical
  unfold longMass
  have H (x : L l) : T (.long x)=false := T0 x
  simp [H,bitCount]

theorem longMass_pos_one (T : Mask (Pos l d m)) (H : 0<longMass T) :
    ∃ x : L l, T (.long x)=true := by
  classical
  rw [longMass_eq_occupied] at H
  obtain ⟨x,X⟩ := Finset.card_pos.1 H
  exact ⟨x,(mem_occupied (X:=fun u : L l => T (.long u)) (x:=x)).1 X⟩

theorem longMass_one_single (T : Mask (Pos l d m)) (H : longMass T=1) :
    ∃ u : L l, LongSingle T u := by
  classical
  rw [longMass_eq_occupied] at H
  obtain ⟨u,U⟩ := Finset.card_eq_one.1 H
  refine ⟨u,fun x => ?_⟩
  apply Bool.eq_iff_iff.2
  change T (.long x)=true ↔ decide (x=u)=true
  rw [←(mem_occupied (X:=fun u : L l => T (.long u)) (x:=x)),U,Finset.mem_singleton,decide_eq_true_eq]

end ReversalFormal.GeneralGates
