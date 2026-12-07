import ReversalFormal.TwoPhaseLengthTwo
namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period turn_zero single emptyMask)
open ReversalFormal.TopBand (bitCount)

abbrev ElevenSolver (P : Spec l d) (m : Nat) : Prop :=
  ∀ T : Mask (Pos l d m), CoreOnly T → (∀ x : L l, T (.long x)=false) →
    (∃ x : S d, row T x=true ∧ row T (turn x 2)=true) → LowerResult P T

theorem buffered_gap_descent_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j2 : row T (turn j 2)=false)
    (near : row T (turn (turn j 1) 2)=true) (i : Fin m) (fullBit : T (.chain i)=true) :
    LowerResult P T := by
  obtain ⟨Y,B,Yc,ey,rank,chosen,rest⟩ := zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 j T C empty j0 j2 i
  have M : turn (turn j 1) 2≠turn j 1 := fun E => alternating_tag D4 (turn j 1) (by rw [E])
  have H : ∃ x : S d, row Y x=true ∧ row Y (turn x 2)=true :=
    ⟨turn j 1,chosen.trans fullBit,(rest _ M).trans near⟩
  obtain ⟨X,Xc,Xl,Xr,A,W⟩ := solve Y Yc ey H
  exact ⟨X,Xc,Xl,Xr.trans rank,BackStep.trans P B.1 A,
    fun cap H R => B.2 cap (by omega) (W cap (by omega) R)⟩

theorem triple_zero_with_buffer_descent_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false)
    (someShort : ∃ x : S d, row T x=true) (someChain : ∃ i : Fin m, T (.chain i)=true) :
    LowerResult P T := by
  obtain ⟨j,A,B,Ct⟩ := receiver_before_short_one T zeroes someShort
  obtain ⟨i,I⟩ := someChain
  exact buffered_gap_descent_using P idPerm pivot1 q2 D4 hd solve m0 T C empty j A B Ct i I

theorem drain_isolated_short_descent_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (CT : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j1 : row T (turn j 1)=true)
    (j2 : row T (turn j 2)=false) (someOther : ∃ x : S d, x≠turn j 1 ∧ row T x=true)
    (iz : Fin m) (iz0 : T (.chain iz)=false) :
    LowerResult P T := by
  classical
  obtain ⟨Y,B,YC,ey,rank,slot,rest⟩ :=
    zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 j T CT empty j0 j2 iz
  have Y0 : row Y j=false := (rest j (fun E => switch_step j ((show (2:Nat)∣4 by decide).trans D4) (by rw [←E]))).trans j0
  have Y1 : row Y (turn j 1)=false := slot.trans iz0
  have Y2 : row Y (turn j 2)=false := (rest _ (fun E =>
    switch_step j ((show (2:Nat)∣4 by decide).trans D4) (by rw [←E]; exact same_step j ((show (2:Nat)∣4 by decide).trans D4)))).trans j2
  obtain ⟨x,N,H⟩ := someOther
  have Yx : row Y x=true := (rest x N).trans H
  have Ybuf : ∃ i : Fin m, Y (.chain i)=true := by
    by_contra! buf
    have yempty (i : Fin m) : Y (.chain i)=false := Bool.eq_false_iff.2 (buf i)
    have eqLong (U : Mask (Pos l d m)) (E : ∀ u : L l, U (.long u)=false) :
        longMass U=0 := by simp [longMass,E,bitCount]
    have W : totalWeight Y=totalWeight T := by
      unfold canonicalPotential at rank
      rwa [eqLong Y ey,eqLong T empty,Nat.add_zero,Nat.add_zero] at rank
    let occ (U : Mask (Pos l d m)) := ReversalFormal.ExitObstructions.occupied U
    have sub : occ Y⊆occ T := by
      intro p R
      have A := ReversalFormal.ExitObstructions.mem_occupied.1 R
      apply ReversalFormal.ExitObstructions.mem_occupied.2
      cases p with
      | long u => rw [ey] at A; contradiction
      | chain u => rw [yempty] at A; contradiction
      | finish => rw [YC.1] at A; contradiction
      | dead => rw [YC.2] at A; contradiction
      | short u =>
        by_cases K : u=turn j 1
        · change row Y u=true at A
          rw [K,Y1] at A; contradiction
        · exact (rest u K).symm.trans A
    have proper : occ Y ⊂ occ T := by
      apply Finset.ssubset_iff_subset_ne.2
      refine ⟨sub,?_⟩
      intro E
      have M : (.short (turn j 1) : Pos l d m)∈occ T :=
        ReversalFormal.ExitObstructions.mem_occupied.2 j1
      rw [←E] at M
      have J := ReversalFormal.ExitObstructions.mem_occupied.1 M
      change row Y (turn j 1)=true at J
      rw [Y1] at J
      contradiction
    have E := Finset.card_lt_card proper
    exact (Nat.ne_of_lt E) W
  obtain ⟨X,XC,L,Xr,A,W⟩ :=
    triple_zero_with_buffer_descent_using P idPerm pivot1 q2 D4 hd solve m0 Y YC ey ⟨j,Y0,Y1,Y2⟩ ⟨x,Yx⟩ Ybuf
  exact ⟨X,XC,L,Xr.trans rank,BackStep.trans P B.1 A,
    fun cap H R => B.2 cap (by omega) (W cap (by omega) R)⟩

theorem major_cases_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T)
    (enough : (∃ x : L l, T (.long x)=true) ∨
      ∀ x y : S d, ∃ z : S d, row T z=true ∧ z≠x ∧ z≠y) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have liftBounds : (∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T) →
      ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
        ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
    rintro ⟨X,B,Xc,Xl,N⟩
    exact ⟨X,Xc,Xl,N,B.1,fun cap H Z => B.2 cap (by omega) Z⟩
  by_cases long : ∃ x : L l, T (.long x)=true
  · exact liftBounds (nonempty_long_descent P idPerm pivot1 q2 D4 hd m0 T C loc long)
  have empty (x : L l) : T (.long x)=false := Bool.eq_false_iff.2 (fun H => long ⟨x,H⟩)
  have more := enough.resolve_left long
  by_cases eleven : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
  · exact solve T C empty eleven
  have no11 (x : S d) (A : row T x=true) : row T (turn x 2)=false :=
    Bool.eq_false_iff.2 (fun B => eleven ⟨x,A,B⟩)
  by_cases fullBuffer : ∃ i : Fin m, T (.chain i)=true
  · by_cases zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false
    · obtain ⟨x,A,_,_⟩ := more 0 0
      exact (triple_zero_with_buffer_descent_using P idPerm pivot1 q2 D4 hd solve m0 T C empty
        zeroes ⟨x,A⟩ fullBuffer)
    have frozen (x : S d) (A : row T x=false) (B : row T (turn x 2)=false) :
        row T (turn x 1)=true :=
      Bool.eq_true_of_not_eq_false (fun H => zeroes ⟨x,A,H,B⟩)
    by_cases iz : ∃ i : Fin m, T (.chain i)=false
    · obtain ⟨i,I⟩ := iz
      obtain ⟨_,j,_,_,E⟩ := find_tie_at T q2 loc
      have j0 : row T j=false := by
        apply Bool.eq_false_iff.2
        intro J
        rw [no11 j J,J] at E
        contradiction
      obtain ⟨x,H,M,_⟩ := more (turn j 1) (turn j 1)
      exact (drain_isolated_short_descent_using P idPerm pivot1 q2 D4 hd solve m0 T C empty
        j j0 (frozen j j0 (E.symm.trans j0)) (E.symm.trans j0) ⟨x,M,H⟩ i I)
    · exact full_chain_frozen_plateau_descent P idPerm pivot1 q2 D4 hd m0 T C empty
        (fun x => Bool.eq_true_of_not_eq_false (fun H => iz ⟨x,H⟩)) loc no11 frozen
  · have ec (x : Fin m) : T (.chain x)=false := Bool.eq_false_iff.2 (fun H => fullBuffer ⟨x,H⟩)
    by_cases isolated : ∃ j : S d, row T j=false ∧ row T (turn j 1)=true ∧ row T (turn j 2)=false
    · obtain ⟨j,A,B,F⟩ := isolated
      obtain ⟨x,H,M,_⟩ := more (turn j 1) (turn j 1)
      exact (drain_isolated_short_descent_using P idPerm pivot1 q2 D4 hd solve m0 T C empty
        j A B F ⟨x,M,H⟩ ⟨0,m0⟩ (ec _))
    · have Z : ZeroTies T := by
        intro x E
        have j0 : row T x=false := by
          apply Bool.eq_false_iff.2
          intro J
          exact eleven ⟨x,J,E.symm.trans J⟩
        exact ⟨j0,Bool.eq_false_iff.2 (fun H => isolated ⟨x,j0,H,E.symm.trans j0⟩)⟩
      exact zeroTies_dimer_descent P idPerm pivot1 q2 hd m0 T C empty ec Z loc more

theorem sparse_core_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (small : ∃ a b : S d, ∀ x : S d, row T x=true → x=a ∨ x=b) :
    CappedCoreRun P m (canonicalPotential T+1) T ∨ LowerResult P T := by
  classical
  have raw : 6≤d+1 := by omega
  have DD := D4
  obtain ⟨v,V⟩ := DD
  have D7 : 7≤d+1 := by omega
  obtain ⟨a,b,sub⟩ := small
  by_cases someShort : ∃ x : S d, row T x=true
  · by_cases someChain : ∃ i : Fin m, T (.chain i)=true
    · right
      exact (triple_zero_with_buffer_descent_using P idPerm pivot1 q2 D4 hd solve m0 T C empty
        (sparse_has_000 T D7 a b sub) someShort someChain)
    · obtain ⟨x,X⟩ := someShort
      by_cases other : ∃ y : S d, row T y=true ∧ y≠x
      · obtain ⟨y,Y,N⟩ := other
        have all (p : Pos l d m) (H : T p=true) : p=.short x ∨ p=.short y := by
          rcases support_core T C empty p H with ⟨z,K,J⟩|⟨i,_,I⟩
          · have Sx := sub x X
            have Sy := sub y Y
            have Sz := sub z J
            rcases Sx with E|E <;> rcases Sy with F|F <;> rcases Sz with G|G
            all_goals first | exact False.elim (N (F.trans E.symm)) | exact Or.inl (K.trans (congrArg Pos.short (G.trans E.symm))) | exact Or.inr (K.trans (congrArg Pos.short (G.trans F.symm)))
          · exact (someChain ⟨i,I⟩).elim
        have E := pair_of_support T x y X Y all
        have potential : canonicalPotential T=2 := E ▸ shortTwo_potential x y N.symm
        by_cases adj : y=turn x 1 ∨ x=turn y 1
        · left
          rw [potential,E]
          rcases adj with D|D
          · rw [D]; exact adjacent_dimer_cap_three P idPerm pivot1 q2 hd x
          · rw [D]
            have W : shortTwo (l:=l) (m:=m) (turn y 1) y=shortTwo y (turn y 1) := by
              funext p; simp [shortTwo,or_comm]
            rw [W]; exact adjacent_dimer_cap_three P idPerm pivot1 q2 hd y
        · by_cases eleven : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
          · exact Or.inr (solve T C empty eleven)
          · let j := turn x d
            have J : turn j 1=x := by rw [show j=turn x d from rfl,turn_add,turn_period]
            have K : turn j 2=turn x 1 := by rw [show (2:Nat)=1+1 by decide,←turn_add,J]
            have n0 : (turn (0:S d) 1)≠0 := by
              intro E
              have W := congrArg Fin.val E
              change (atS d 1).val=0 at W
              rw [at_val _ (by omega)] at W
              contradiction
            have n1 : turn x 1≠x := by
              intro E
              apply n0
              apply turn_inj x.val
              rw [turn_plus_comm,CoprimeThree.turn_start,E]
            have j0 : row T j=false := by
              apply Bool.eq_false_iff.2
              intro H
              rcases all (.short j) H with A|B
              · have U := Pos.short.inj A
                rw [U] at J
                exact n1 J
              · have U := Pos.short.inj B
                rw [U] at J
                exact adj (.inr J.symm)
            have j2 : row T (turn j 2)=false := by
              apply Bool.eq_false_iff.2
              intro H
              rcases all (.short (turn j 2)) H with A|B
              · exact n1 (K.symm.trans (Pos.short.inj A))
              · exact adj (.inl ((Pos.short.inj B).symm.trans K))
            exact Or.inr ((drain_isolated_short_descent_using P idPerm pivot1 q2 D4 hd solve m0
              T C empty j j0 (J.symm ▸ X) j2 ⟨y,by rw [J]; exact N,Y⟩ ⟨0,m0⟩
              (Bool.eq_false_iff.2 (fun H => someChain ⟨_,H⟩))))
      · have E := singleton_of_support T (.short x) X (by
          intro p H
          rcases support_core T C empty p H with ⟨z,K,J⟩|⟨i,_,M⟩
          · 
            have G : z=x := Classical.byContradiction (fun E => other ⟨z,J,E⟩)
            exact K.trans (congrArg Pos.short G)
          · exact (someChain ⟨i,M⟩).elim)
        left
        rw [E,potential_short_single]
        exact short_single_cap_two P idPerm q2 hd x
  · by_cases chainOne : ∃ x : Fin m, T (.chain x)=true
    · obtain ⟨i,I⟩ := chainOne
      by_cases chainTwo : ∃ j : Fin m, T (.chain j)=true ∧ j≠i
      · obtain ⟨j,J,N⟩ := chainTwo
        have phi := long_empty_two_chain_bits T C empty i j I J N.symm
        have S0 (x : S d) : row T x=false := Bool.eq_false_iff.2 (fun H => someShort ⟨x,H⟩)
        obtain ⟨Y,A,YC,LY,rank,Y1,Yrest⟩ :=
          zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 0 T C empty (S0 _) (S0 _) i
        rw [I] at Y1
        have subY (x : S d) (H : row Y x=true) : x=turn (0:S d) 1 := by
          by_contra E
          rw [Yrest x E,S0] at H
          contradiction
        have buf : ∃ j : Fin m, Y (.chain j)=true := by
          by_contra H
          have EY := singleton_of_support Y (.short (turn (0:S d) 1)) Y1 (by
            intro p P
            rcases support_core Y YC LY p P with ⟨x,K,X⟩|⟨i,_,J⟩
            · exact K.trans (congrArg Pos.short (subY _ X))
            · exact (H ⟨i,J⟩).elim)
          rw [EY,potential_short_single] at rank
          omega
        have zeros := sparse_has_000 Y D7 (turn 0 1) (turn 0 1) (fun _ H => Or.inl (subY _ H))
        obtain ⟨X,CX,L,w,B,W⟩ := triple_zero_with_buffer_descent_using P idPerm pivot1 q2 D4 hd solve m0
          Y YC LY zeros ⟨_,Y1⟩ buf
        exact Or.inr ⟨X,CX,L,w.trans rank,BackStep.trans P A.1 B,
          fun cap H R => A.2 cap (by omega) (W cap (by omega) R)⟩
      · have E := singleton_of_support T (.chain i) I (by
          intro p H
          rcases support_core T C empty p H with ⟨x,_,J⟩|⟨j,K,J⟩
          · exact (someShort ⟨x,J⟩).elim
          · have F : j=i := Classical.byContradiction (fun M => chainTwo ⟨j,J,M⟩)
            exact K.trans (congrArg Pos.chain F))
        left
        rw [E,potential_chain_single]
        exact chain_single_cap_two P idPerm q2 hd i
    · have E := empty_of_support T (by
        intro p H
        rcases support_core T C empty p H with ⟨x,_,J⟩|⟨i,_,J⟩
        · exact someShort ⟨x,J⟩
        · exact chainOne ⟨i,J⟩)
      left
      rw [E]
      exact .empty

theorem two_phase_local_capped_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T) : CappedCoreRun P m (canonicalPotential T+1) T := by
  classical
  have induction' (n : Nat) : ∀ (U : Mask (Pos l d m)), CoreOnly U → HasLocalPhase U →
      canonicalPotential U=n → CappedCoreRun P m (canonicalPotential U+1) U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U UC UL eq
      have Branch : CappedCoreRun P m (canonicalPotential U+1) U ∨ LowerResult P U := by
        by_cases H : (∃ x : L l, U (.long x)=true) ∨
            ∀ x y : S d, ∃ z : S d, row U z=true ∧ z≠x ∧ z≠y
        · exact Or.inr (major_cases_using P idPerm pivot1 q2 D4 hd solve m0 U UC UL H)
        · push_neg at H
          obtain ⟨noLong,x,y,cover⟩ := H
          have E (x : L l) : U (.long x)=false := Bool.eq_false_iff.mpr (noLong x)
          have small : ∃ a b : S d, ∀ z : S d, row U z=true → z=a ∨ z=b := by
            refine ⟨x,y,?_⟩
            intro z Z
            by_contra! nec
            exact nec.2 (cover z Z nec.1)
          exact sparse_core_using P idPerm pivot1 q2 D4 hd solve m0 U UC E small
      rcases Branch with B|⟨X,XC,XL,rank,_,lift⟩
      · exact B
      · have LT : canonicalPotential X<n := by omega
        have Xr := ih _ LT X XC XL rfl
        exact lift _ (by omega) (Xr.weaken (by omega))
  exact induction' _ T C loc rfl

theorem two_phase_reachable_iff_local_using (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (solve : ElevenSolver P m) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T := by
  constructor
  · rintro ⟨w,W⟩
    have wn : w≠[] := by
      rintro rfl
      have H := congrFun W (.finish : Pos l d m)
      change true=T .finish at H
      rw [C.1] at H
      contradiction
    have hz : 0<l := by
      have E : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
      by_contra! H
      have Y : l=0 := by omega
      subst l
      simp at E
    exact W ▸ reachable_has_local_phase hz P w wn
  · intro L
    exact (two_phase_local_capped_using P idPerm pivot1 q2 D4 hd solve m0 T C L).hit




theorem length_two_local_prefix_word (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) (T : Mask (Pos 1 d m)) (C : CoreOnly T) (loc : HasLocalPhase T) :
    ∃ w : Word, w≠[] ∧ play (machine P m) (machine P m).final w=T ∧
      ∀ k : Nat, 0<k →
        canonicalPotential (play (machine P m) (machine P m).final (w.take k))≤canonicalPotential T+1 :=
  (two_phase_local_capped_using P idPerm pivot1 q2 D4 hd
    (fun U UC E => length_two_eleven_descent P idPerm pivot1 q2 D4 hd m0 U UC E) m0 T C loc).actual_prefix_word

theorem length_two_reachable_iff_local (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) (T : Mask (Pos 1 d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T :=
  two_phase_reachable_iff_local_using P idPerm pivot1 q2 D4 hd
    (fun U UC E => length_two_eleven_descent P idPerm pivot1 q2 D4 hd m0 U UC E) m0 T C

noncomputable def length_two_residual_equiv (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) :
    Unit ⊕ LocalCore 1 d m ≃ Residuals (reverseLang (accepts (machine P m))) := by
  classical
  let R (u : Unit ⊕ LocalCore 1 d m) : Reached (machine P m) :=
    match u with
    | .inl _ => ⟨(machine P m).final,⟨[],rfl⟩⟩
    | .inr T => ⟨T.val,(length_two_reachable_iff_local P idPerm pivot1 q2 D4 hd m0 T.val T.prop.1).2 T.prop.2⟩
  have I : Function.Injective R := by
    intro u v E
    have H := congrArg Subtype.val E
    cases u with
    | inl u =>
      cases v with
      | inl v => cases u; cases v; rfl
      | inr v =>
        have K := congrFun H (.finish : Pos 1 d m)
        change true=v.val .finish at K
        rw [v.prop.1.1] at K
        contradiction
    | inr u =>
      cases v with
      | inl v =>
        have K := congrFun H (.finish : Pos 1 d m)
        change u.val .finish=true at K
        rw [u.prop.1.1] at K
        contradiction
      | inr v => exact congrArg Sum.inr (Subtype.ext H)
  have S : Function.Surjective R := by
    intro Y
    obtain ⟨w,W⟩ := Y.prop
    by_cases N : w=[]
    · subst w
      exact ⟨.inl (),Subtype.ext W⟩
    · have C : CoreOnly Y.val := W ▸ nonempty_reverse_core P w N
      have L : HasLocalPhase Y.val := W ▸ reachable_has_local_phase (by omega) P w N
      exact ⟨.inr ⟨Y.val,C,L⟩,Subtype.ext rfl⟩
  let e := reverseResiduals P m hd
  exact (Equiv.ofBijective R ⟨I,S⟩).trans ⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩

/-- The exact residual count for the length-two exception. It is precisely
the same parity formula, evaluated with half long length one. -/
theorem length_two_reversal_card (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (hd : 3*q 1 d≤d+1)
    (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m0 : 0<m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2+2*(e+1))-(4+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  have E := Nat.card_congr (length_two_residual_equiv P idPerm pivot1 q2 D4 hd m0)
  rw [Nat.card_sum,Nat.card_congr (localProfileEquiv (h:=1) (show 1+1=1*2 by decide) SE q2),
    good_rows_count 1 e m ev] at E
  simpa using E.symm

theorem length_two_standard_2_8_1 :
    Nat.card (Residuals (reverseLang (accepts (machine (standardSpec 1 7 (by decide)) 1))))=1401 := by
  rw [length_two_reversal_card (e:=3) _ (by intro; rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  decide

theorem length_two_standard_2_12_1 :
    Nat.card (Residuals (reverseLang (accepts (machine (standardSpec 1 11 (by decide)) 1))))=24057 := by
  rw [length_two_reversal_card (e:=5) _ (by intro; rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  decide


/-- Unified count for every long length in the two-phase, mixed,
even-component, identity model, including its length-two boundary. -/
theorem identity_two_phase_reversal_card_all_lengths (P : Spec l d)
    (idPerm : ∀ x, P.perm.toFun x=x) (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (LE : l+1=h*2) (SE : d+1=(e+1)*2)
    (ev : Even (e+1)) (m0 : 0<m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  by_cases H : h=1
  · have L : l=1 := by omega
    subst h l
    exact length_two_reversal_card P idPerm pivot1 q2 hd SE ev m0
  · exact two_phase_reversal_card P idPerm pivot1 q2 hd LE SE ev (by omega) m0

/-- Explicit ordinary binary prefix-free DFA and both minimal state
counts in the mixed even two-phase identity model, for all parameters. -/
theorem identity_two_phase_standard_all_lengths {h e m : Nat} (hp : 0<h)
    (ev : Even (e+1)) (H : 3≤e+1) (cop : Nat.Coprime h (e+1)) (m0 : 0<m) :
    let l := 2*h-1
    let d := 2*(e+1)-1
    let P := standardSpec l d (by dsimp [l]; omega)
    let A := machine P m
    prefixFree (accepts A) ∧
    Nat.card (Residuals (accepts A)) = 2*h+2*(e+1)+m+2 ∧
    Nat.card (Residuals (reverseLang (accepts A))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  dsimp only
  let l := 2*h-1
  let d := 2*(e+1)-1
  have LE : l+1=h*2 := by dsimp [l]; omega
  have SE : d+1=(e+1)*2 := by dsimp [d]; omega
  have q2 : q l d=2 := by
    unfold q
    rw [LE,SE,Nat.gcd_mul_right,show h.gcd (e+1)=1 from cop,one_mul]
  have hd : 3*q l d≤d+1 := by rw [q2,SE]; omega
  let P := standardSpec l d (by dsimp [l]; omega)
  change prefixFree (accepts (machine P m)) ∧ _ ∧ _
  refine ⟨isPrefixFree P m,?_,?_⟩
  · change Nat.card (Residuals (accepts (machine P m)))=_
    rw [source_card P m hd]
    omega
  · exact identity_two_phase_reversal_card_all_lengths P (fun _ => rfl) (by
      apply Fin.ext
      have z : (1:Nat)<l+1 := by omega
      simp [P,standardSpec,turn,Nat.mod_eq_of_lt z]) q2 hd LE SE ev m0

end ReversalFormal.GeneralGates
