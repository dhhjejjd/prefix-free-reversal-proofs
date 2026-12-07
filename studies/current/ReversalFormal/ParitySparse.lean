import ReversalFormal.ParitySmall

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_period turn_inj single)

theorem parity_sparse_core_classification (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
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
      exact parity_triple_zero_with_buffer_descent P odd pivot1 q2 D4 hd L4 m0 T C empty
        (sparse_has_000 T D7 a b sub) someShort someChain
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
          · rw [D]; exact parity_adjacent_dimer_cap_three P odd pivot1 q2 hd x
          · rw [D]
            have W : shortTwo (l:=l) (m:=m) (turn y 1) y=shortTwo y (turn y 1) := by
              funext p; simp [shortTwo,or_comm]
            rw [W]; exact parity_adjacent_dimer_cap_three P odd pivot1 q2 hd y
        · by_cases eleven : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
          · obtain ⟨j,j1,j2⟩ := eleven
            obtain ⟨X,B,XC,XL,W,F⟩ :=
              parity_empty_long_eleven_unit_rise_descent P odd pivot1 q2 D4 hd m0 L4 T C empty j j1 j2
            exact Or.inr ⟨X,XC,XL,W,B,F⟩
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
            exact Or.inr (parity_drain_isolated_short_descent P odd pivot1 q2 D4 hd L4 m0
              T C empty j j0 (J.symm ▸ X) j2 ⟨y,by rw [J]; exact N,Y⟩ ⟨0,m0⟩
              (Bool.eq_false_iff.2 (fun H => someChain ⟨_,H⟩)))
      · have E := singleton_of_support T (.short x) X (by
          intro p H
          rcases support_core T C empty p H with ⟨z,K,J⟩|⟨i,_,M⟩
          · 
            have G : z=x := Classical.byContradiction (fun E => other ⟨z,J,E⟩)
            exact K.trans (congrArg Pos.short G)
          · exact (someChain ⟨i,M⟩).elim)
        left
        rw [E,potential_short_single]
        exact parity_short_single_cap_two P q2 hd x
  · by_cases chainOne : ∃ x : Fin m, T (.chain x)=true
    · obtain ⟨i,I⟩ := chainOne
      by_cases chainTwo : ∃ j : Fin m, T (.chain j)=true ∧ j≠i
      · obtain ⟨j,J,N⟩ := chainTwo
        have phi := long_empty_two_chain_bits T C empty i j I J N.symm
        have S0 (x : S d) : row T x=false := Bool.eq_false_iff.2 (fun H => someShort ⟨x,H⟩)
        obtain ⟨Y,A,YC,LY,rank,Y1,Yrest⟩ :=
          parity_zero_long_shuttle P pivot1 q2 hd m0 0 T C empty (S0 _) (S0 _) i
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
        obtain ⟨X,CX,L,w,B,lift⟩ := parity_triple_zero_with_buffer_descent P odd pivot1 q2 D4 hd L4 m0
          Y YC LY zeros ⟨_,Y1⟩ buf
        exact Or.inr ⟨X,CX,L,w.trans rank,BackStep.trans P A.1 B,
          fun cap H R => A.2 cap (by omega) (lift cap (by omega) R)⟩
      · have E := singleton_of_support T (.chain i) I (by
          intro p H
          rcases support_core T C empty p H with ⟨x,_,J⟩|⟨j,K,J⟩
          · exact (someShort ⟨x,J⟩).elim
          · have F : j=i := Classical.byContradiction (fun M => chainTwo ⟨j,J,M⟩)
            exact K.trans (congrArg Pos.chain F))
        left
        rw [E,potential_chain_single]
        exact parity_chain_single_cap_two P q2 hd i
    · have E := empty_of_support T (by
        intro p H
        rcases support_core T C empty p H with ⟨x,_,J⟩|⟨i,_,J⟩
        · exact someShort ⟨x,J⟩
        · exact chainOne ⟨i,J⟩)
      left
      rw [E]
      exact .empty



end ReversalFormal.GeneralGates
