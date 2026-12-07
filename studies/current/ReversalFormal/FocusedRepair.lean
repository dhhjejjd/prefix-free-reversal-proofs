import ReversalFormal.ConcreteFocus

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (single emptyMask turn turn_inj turn_zero)
open ReversalFormal.TopBand (bitCount)

theorem potential_long_single (a : L l) :
    canonicalPotential (single (.long a) : Mask (Pos l d m))=2 := by
  classical
  have W : ExitObstructions.occupied (single (.long a) : Mask (Pos l d m))={.long a} := by
    ext x
    simp [single]
  simp [canonicalPotential,totalWeight,W,longMass,single,bitCount]

theorem short_pivot_single_back (U : Spec c d) (q2 : q c d=2)
    (hd : 3*q c d≤d+1) (m0 : 0<m) :
    back U (single (.short (turn 0 (tau d))) : Mask (Pos c d m))=single (.long U.pivot) := by
  have tau1 : tau d=1 := by simp [tau,show d+1≠3 by omega]
  have off1 : offset c d=1 := by simp [offset,q2]
  have D : turn (0:S d) (offset c d+tau d)≠turn 0 (tau d) := by
    intro A
    have B := congrArg Fin.val A
    change (0+(offset c d+tau d))%(d+1)=(0+tau d)%(d+1) at B
    simp [tau1,off1,Nat.mod_eq_of_lt (show 2<d+1 by omega),
      Nat.mod_eq_of_lt (show 1<d+1 by omega)] at B
  funext x
  cases x with
  | long i =>
    by_cases i0 : i=0
    · subst i
      simp [back,gate,single,U.pivot_ne_zero,Ne.symm U.pivot_ne_zero]
    · by_cases ip : i=U.pivot <;> simp [back,gate,single,i0,ip,U.pivot_ne_zero]
  | short i =>
    by_cases i0 : i=0 ∨ i=dup c d
    · simp [back,gate,single,i0]
    · by_cases io : i=turn 0 (offset c d)
      · have N : ¬((turn (0:S d) (offset c d))=0 ∨ turn 0 (offset c d)=dup c d) := io ▸ i0
        simp [back,gate,single,i0,io,chainHead,m0,N]
      · have N : turn i (tau d)≠turn 0 (tau d) :=
          fun E => i0 (Or.inl (turn_inj _ E))
        simp [back,gate,single,i0,io,N]
  | chain i =>
    unfold back
    by_cases H : i.val+1<m <;> simp [gate,nextChain,H,single,D]
  | finish | dead => rfl

theorem local_long_single (U : Spec c d) (q2 : q c d=2) (a : L c) :
    HasLocalPhase (single (.long a) : Mask (Pos c d m)) := by
  have E : 0<c := by
    have D : 2∣c+1 := q2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨j,J⟩ := D
    omega
  obtain ⟨b,B⟩ : ∃ b : L c, b≠a := by
    by_cases H : (0:L c)=a
    · refine ⟨⟨1,by omega⟩,fun K => ?_⟩
      have J := congrArg Fin.val (K.trans H.symm)
      simp at J
    · exact ⟨0,H⟩
  exact ⟨b.val,by simp [bothPhase,single,CoprimeThree.turn_start,B]⟩

theorem focused_singleton_repair (P : Spec l d) (U : Spec c d)
    (q2 : q c d=2) (hd : 3*q c d≤d+1) (m0 : 0<m)
    (pivot : U.pivot=turn 0 1) (G : Mask (Pos l d m) → Prop)
    (F : FocusedLift P U m G) (Z : Mask (Pos l d m)) (ZG : G Z)
    (ZP : F.project Z=single (.long 0)) :
    ∃ Y, G Y ∧ canonicalPotential Y+1=canonicalPotential Z ∧ CappedBackStep P Z Y := by
  let S : Mask (Pos c d m) := single (.short (turn 0 (tau d)))
  let Lm : Mask (Pos c d m) := single (.long U.pivot)
  have CL : CoreOnly Lm := ⟨rfl,rfl⟩
  have CS : CoreOnly S := ⟨rfl,rfl⟩
  have step : back U S=Lm := short_pivot_single_back U q2 hd m0
  have rotate : rotated Lm 1=single (.long 0) := by
    funext x
    have H (i : L c) : turn i 1=U.pivot ↔ i=0 := by
      rw [pivot]
      exact ⟨turn_inj _,congrArg (fun z => turn z 1)⟩
    cases x <;> simp [Lm,rotated,coreTurn,single,H]
  obtain ⟨W,WG,WP,WO,ZW⟩ := F.spin Z 1 Lm ZG (ZP.trans rotate.symm) CL
    (local_long_single U q2 U.pivot)
  have SL : HasLocalPhase S := by
    have hc : 0<c := by
      have D : 2∣c+1 := q2 ▸ Nat.gcd_dvd_left _ _
      obtain ⟨n,N⟩ := D
      omega
    obtain ⟨w,N,E,_⟩ := (parity_short_single_cap_two (m:=m) U q2 hd (turn 0 (tau d))).actual_prefix_word
    unfold S
    exact E ▸ reachable_has_local_phase hc U w N
  obtain ⟨Y,YG,YP,YO,WY⟩ := F.gate W S WG (WP.trans step.symm) CS SL
  have zr := F.potential Z
  have wr := F.potential W
  have yr := F.potential Y
  rw [ZP,potential_long_single] at zr
  rw [WP,show canonicalPotential Lm=2 from potential_long_single _,WO] at wr
  rw [YP,show canonicalPotential S=1 from potential_short_single _,YO,WO] at yr
  exact ⟨Y,YG,by omega,capped_back_trans P Z W Y ZW WY (by omega)⟩

end ReversalFormal.GeneralGates
