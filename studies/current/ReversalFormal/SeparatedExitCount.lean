import ReversalFormal.SeparatedExitReach
import ReversalFormal.FixedCosetObstruction

namespace ReversalFormal.SeparatedExitCopy
open ReversalFormal
open ReversalFormal.GeneralGates (longGrid longGrid_residue)

abbrev Fiber (l g : Nat) (r : Fin g) := {x : Core l // x.val%g=r.val}
abbrev Nonzero (Q : Type*) := {X : Mask Q // X≠fun _ => false}

theorem fiber_card (l g m : Nat) (E : l+1=g*m) (r : Fin g) :
    Nat.card (Fiber l g r)=m := by
  let grid := longGrid l g m (by rw [E,Nat.mul_comm])
  let f (x : Fin m) : Fiber l g r := ⟨grid (x,r),longGrid_residue l g m _ x r⟩
  have inj : Function.Injective f := fun _ _ K =>
    congrArg Prod.fst (grid.injective (congrArg Subtype.val K))
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨⟨y,s⟩,S⟩ := grid.surjective x.val
    have H : (grid (y,s)).val%g=s.val := longGrid_residue l g m _ y s
    have V : s=r := Fin.ext (by rw [S,x.prop] at H; exact H.symm)
    subst s
    exact ⟨y,Subtype.ext S⟩
  rw [←Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩),Nat.card_fin]

theorem nonzero_card (Q : Type*) [Fintype Q] :
    Nat.card (Nonzero Q)=2^Nat.card Q-1 := by
  classical
  have C := Nat.card_congr (Equiv.sumCompl (fun X : Mask Q => X=(fun _ => false)))
  rw [Nat.card_sum,Nat.card_fun,show Nat.card Bool=2 by simp] at C
  have U : Nat.card {X : Mask Q // X=(fun _ => false)}=1 := Nat.card_unique
  rw [U] at C
  change 1+Nat.card (Nonzero Q)=2^Nat.card Q at C
  omega

noncomputable def embedFiber {l g : Nat} (r : Fin g) (X : Mask (Fiber l g r)) :
    Mask (Core l) := fun x => if h : x.val%g=r.val then X ⟨x,h⟩ else false

theorem embedFiber_restrict {l g : Nat} (r : Fin g) (X : Mask (Fiber l g r))
    (x : Fiber l g r) : embedFiber r X x.val=X x := dif_pos x.prop

theorem embedFiber_support {l g : Nat} (r : Fin g) (X : Mask (Fiber l g r)) :
    OnBlock g r.val (embedFiber r X) := by
  intro x H
  by_contra N
  simp [embedFiber,N] at H

theorem embedFiber_nonzero {l g : Nat} (r : Fin g) (X : Nonzero (Fiber l g r)) :
    embedFiber r X.val≠fun _ => false := by
  intro E
  apply X.prop
  funext x
  exact (embedFiber_restrict r X.val x).symm.trans (congrFun E x.val)

theorem embedFiber_inj {l g : Nat} {r s : Fin g}
    (X : Nonzero (Fiber l g r)) (Y : Nonzero (Fiber l g s))
    (E : embedFiber r X.val=embedFiber s Y.val) : r=s := by
  have N : ∃ x, embedFiber r X.val x=true := by
    by_contra! H
    exact embedFiber_nonzero r X (funext (fun x => Bool.eq_false_iff.mpr (H x)))
  obtain ⟨x,W⟩ := N
  have A := embedFiber_support r X.val x W
  have B := embedFiber_support s Y.val x (by rwa [←E])
  exact Fin.ext (A.symm.trans B)

noncomputable def reached_decomposition (l g m : Nat) (gp : 2≤g) (lg : 1≤l) (E : l+1=g*m) :
    Unit ⊕ (Unit ⊕ (Σ r : Fin g, Nonzero (Fiber l g r))) ≃ Reached (machine l g) := by
  classical
  let F := (machine l g).final
  let P : Unit ⊕ (Unit ⊕ (Σ r : Fin g, Nonzero (Fiber l g r))) → Reached (machine l g)
    | .inl () => ⟨F,⟨[],rfl⟩⟩
    | .inr (.inl ()) => ⟨lift (fun _ => false),⟨[true],read_final_spin l g⟩⟩
    | .inr (.inr ⟨r,X⟩) => ⟨lift (embedFiber r X.val),
        (one_block_hit_iff l g m gp lg E _).mpr ⟨r,embedFiber_support r X.val⟩⟩
  have LiftI : Function.Injective (lift : Mask (Core l) → Mask (Q l)) :=
    fun T U h => funext (fun x => congrFun h (.inl x))
  have seedD (X : Mask (Core l)) : F≠lift X := by
    intro H
    have W := congrFun H (.inr true)
    contradiction
  refine Equiv.ofBijective P ⟨?_,?_⟩
  · rintro (⟨⟩|(⟨⟩|⟨r,X⟩)) (⟨⟩|(⟨⟩|⟨s,Y⟩)) H
    all_goals have W := congrArg (fun z : Reached (machine l g) => z.val) H
    · rfl
    · exact (seedD _ W).elim
    · exact (seedD _ W).elim
    · exact (seedD _ W.symm).elim
    · rfl
    · exact (embedFiber_nonzero s Y (LiftI W.symm)).elim
    · exact (seedD _ W.symm).elim
    · exact (embedFiber_nonzero r X (LiftI W)).elim
    · have V : embedFiber r X.val=embedFiber s Y.val := LiftI W
      obtain rfl := embedFiber_inj X Y V
      have A : X=Y := Subtype.ext (funext (fun x =>
        (embedFiber_restrict r X.val x).symm.trans
          ((congrFun V x.val).trans (embedFiber_restrict r Y.val x))))
      rw [A]
  · rintro ⟨T,w,W⟩
    by_cases Z : w=[]
    · subst w
      exact ⟨.inl (),Subtype.ext W⟩
    · obtain ⟨U,⟨r,R⟩,V⟩ := reached_one_block l g (by omega) ⟨m,E⟩ w Z
      have Q : lift U=T := V.symm.trans W
      by_cases N : U=(fun _ => false)
      · refine ⟨.inr (.inl ()),Subtype.ext ?_⟩
        change lift (fun _ => false)=T
        rw [←N]
        exact Q
      · let X : Mask (Fiber l g r) := fun x => U x.val
        have K : embedFiber r X=U := by
          funext x
          by_cases A : x.val%g=r.val
          · exact dif_pos A
          · have B : U x=false := Bool.eq_false_iff.mpr (fun u => A (R x u))
            rw [embedFiber,dif_neg A,B]
        have C : X≠fun _ => false := by
          intro J
          apply N
          rw [←K,J]
          funext x
          unfold embedFiber
          split <;> rfl
        exact ⟨.inr (.inr ⟨r,⟨X,C⟩⟩),Subtype.ext ((congrArg lift K).trans Q)⟩

theorem exact_reversal_count (l g m : Nat) (gp : 2≤g) (lg : 1≤l) (E : l+1=g*m) :
    Nat.card (Residuals (reverseLang (accepts (machine l g))))=2+g*(2^m-1) := by
  classical
  let p := reversedEquiv (machine l g) (machine_accessible l g)
  let e : Reached (machine l g) ≃ Residuals (reverseLang (accepts (machine l g))) :=
    ⟨p.toFun,p.invFun,p.left_inv,p.right_inv⟩
  letI (r : Fin g) : Fintype (Nonzero (Fiber l g r)) := Fintype.ofFinite _
  rw [←Nat.card_congr e,←Nat.card_congr (reached_decomposition l g m gp lg E),
    Nat.card_sum,Nat.card_sum,Nat.card_sigma]
  have H (r : Fin g) :
      Nat.card (Nonzero (Fiber l g r))=2^m-1 := by
    rw [nonzero_card,fiber_card l g m E r]
  simp_rw [H]
  simp
  omega

theorem separated_family (g m : Nat) (gp : 2≤g) (mp : 1≤m) :
    ∃ D : DFA (Q (g*m-1)), accessible D ∧ separation D ∧ prefixFree (accepts D) ∧
      Nat.card (Q (g*m-1))=g*m+2 ∧
      Nat.card (Residuals (reverseLang (accepts D)))=2+g*(2^m-1) := by
  have hm := Nat.mul_le_mul_left g mp
  have N : g*m-1+1=g*m := by omega
  let l := g*m-1
  exact ⟨machine l g,machine_accessible l g,machine_separates l g,machine_prefixfree l g,
    by simp [Q,Core,Nat.card_sum,N],exact_reversal_count l g m gp (by omega) N⟩

theorem fourteen_state_witnesses :
    Nat.card (Residuals (reverseLang (accepts (machine 11 2))))=128 ∧
    Nat.card (Residuals (reverseLang (accepts (machine 11 3))))=47 ∧
    Nat.card (Residuals (reverseLang (accepts (machine 11 4))))=30 := by
  exact ⟨(exact_reversal_count 11 2 6 (by decide) (by decide) (by decide)).trans (by decide),
    (exact_reversal_count 11 3 4 (by decide) (by decide) (by decide)).trans (by decide),
    (exact_reversal_count 11 4 3 (by decide) (by decide) (by decide)).trans (by decide)⟩

end ReversalFormal.SeparatedExitCopy
