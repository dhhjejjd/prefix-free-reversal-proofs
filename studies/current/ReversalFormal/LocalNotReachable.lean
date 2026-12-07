import ReversalFormal.OddPrimePhasePin

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

/-- If the gate merges no pair, every short coloring passes the local
one-hole test, but no such one-hole mask is globally reachable for L≥3. -/
theorem no_merge_local_not_reachable (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (inj : ∀ x y : F.CoreState D, D.step x.val (!a)=D.step y.val (!a) → x=y)
    (C : Mask (Outside p h)) :
    C∈phaseAdmissible D F a p h ∧ ¬F.CoreHit D (phaseOneHole D F p h C) := by
  classical
  have off (x y : F.CoreState D) (ne : x≠y) (eq : D.step x.val (!a)=D.step y.val (!a)) :
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h := (ne (inj x y eq)).elim
  let W := phaseOneHole D F p h C
  have hh : h∈PairOrbits.Points p h := ⟨0,by simp⟩
  have h0 : W h=false := by
    change phaseOneHole D F p h C h=false
    rw [phaseOneHole_on D F p h C h hh]
    simp
  obtain ⟨P,EP,_⟩ := (gate_predecessor_iff D F (!a) W W).2
    ⟨fun x hx => by rw [he,Finset.mem_singleton] at hx; rwa [hx],
      fun x y E => congrArg W (inj x y E)⟩
  refine ⟨(phase_compatible_iff D F a p h he off C).2 ⟨0,P,?_⟩,?_⟩
  · change ordinaryGate D F (!a) P=fun z => W ((p^(0:ℤ)) z)
    simpa using EP
  · intro hit
    obtain ⟨w,_,E⟩ := hit
    have heavy := one_long_hole_heavy D F p h hl W ⟨h,hh⟩
      (phaseOneHole_on D F p h C)
    have b := no_merge_weight D F a p hp h he inj w
    have sz : (occupied (F.coreRead D (play D D.final w))).card≤(occupied (play D D.final w)).card := by
      apply Finset.card_le_card_of_injOn (fun z : F.CoreState D => z.val)
      · intro z hz
        have v := mem_occupied.1 hz
        exact mem_occupied.2 v
      · intro x _ y _ E
        exact Subtype.ext E
    rw [E] at sz
    change 1<(occupied (phaseOneHole D F p h C)).card at heavy
    omega

end ReversalFormal.ExitObstructions
