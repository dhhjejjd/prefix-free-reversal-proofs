import ReversalFormal.EvenPhaseUpper

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_start)
open scoped BigOperators

def EqNeighbor (B : Fin (e+1)→Bool) : Prop :=
  ∃ i, B i=B (turn i 1)

theorem alternating_rows_count (e : ℕ) (ev : Even (e+1)) :
    Nat.card {B : Fin (e+1)→Bool // EqNeighbor B}=2^(e+1)-2 := by
  classical
  let A := Fin (e+1)→Bool
  let bad := {B : A // ¬EqNeighbor B}
  let parity (b : Bool) (i : Fin (e+1)) := if i.val%2=0 then b else !b
  have alt (b : Bool) : ¬EqNeighbor (parity b) := by
    rintro ⟨i,J⟩
    have I := i.isLt
    obtain ⟨v,V⟩ := ev
    by_cases stop : i.val+1<e+1
    · have III : (turn i 1).val=i.val+1 := by simp [turn,Nat.mod_eq_of_lt stop]
      unfold parity at J
      rw [III] at J
      by_cases tv : i.val%2=0
      · have nt : ¬(i.val+1)%2=0 := by omega
        simp [tv,nt] at J
      · have nt : (i.val+1)%2=0 := by omega
        simp [tv,nt] at J
    · have endI : i.val+1=e+1 := by omega
      have III : (turn i 1).val=0 := by simp [turn,endI]
      have nz : i.val%2≠0 := by omega
      simp [parity,III,nz] at J
  have unique (B : A) (no : ¬EqNeighbor B) (i : Fin (e+1)) : B i=parity (B 0) i := by
    have atN (n : ℕ) (N : n<e+1) : B ⟨n,N⟩=parity (B 0) ⟨n,N⟩ := by
      induction n with
      | zero => simp [parity]
      | succ n ih =>
        have nlt : n<e+1 := by omega
        let j : Fin (e+1) := ⟨n,nlt⟩
        have step : turn j 1=⟨n+1,N⟩ := by
          apply Fin.ext
          simp [turn,j,Nat.mod_eq_of_lt N]
        have force : B ⟨n+1,N⟩= !(B j) := by
          have J : B j≠B ⟨n+1,N⟩ := fun E => no ⟨j,step.symm ▸ E⟩
          cases X : B j <;> cases Y : B ⟨n+1,N⟩ <;> simp_all
        rw [force,ih nlt]
        unfold parity
        change (!(if n%2=0 then B 0 else !(B 0)))=if (n+1)%2=0 then B 0 else !(B 0)
        by_cases J : n%2=0
        · have U : (n+1)%2≠0 := by omega
          simp [J,U]
        · have U : (n+1)%2=0 := by omega
          simp [J,U]
    exact atN i.val i.isLt
  let e0 : bad ≃ Bool :=
    ⟨fun x => x.val 0,fun b => ⟨parity b,alt b⟩,
      fun x => Subtype.ext (funext (fun i => (unique x.val x.prop i).symm)),fun b => by simp [parity]⟩
  have D : Nat.card bad=2 := by simpa using Nat.card_congr e0
  have E := Nat.card_congr (Equiv.sumCompl (fun B : A => EqNeighbor B))
  rw [Nat.card_sum] at E
  change Nat.card {B : A // EqNeighbor B}+Nat.card bad=Nat.card A at E
  have C : Nat.card A=2^(e+1) := by dsimp [A]; simp
  exact Nat.eq_sub_of_add_eq (by simpa only [D,C] using E)

end ReversalFormal.GeneralGates
