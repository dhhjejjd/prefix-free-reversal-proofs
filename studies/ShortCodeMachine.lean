import ReversalFormal.ShortCodeResiduals
import ReversalFormal.SharedReverseQuotients

namespace ShortCodeMachine
open BifixPaddingResiduals PairCodeMachine ShortSelectorCode ShortCodeResiduals
open PairCodeResiduals (Letter Lang Bits residuals)
open SharedReverseQuotients (reached residuals_reached)

inductive Trie where | one | two | three
  deriving DecidableEq

def triePrefix : Trie → List Bool
  | .one => [true]
  | .two => [true,false]
  | .three => [true,false,false]

def c1 : List Bool := [true]
def c2 : List Bool := [false,true]
def c3 : List Bool := [false,false,true]

abbrev Triple (Q : Type*) := Q × Q × Q

def A : Letter := (false,false)
def B : Letter := (false,true)
def D : Letter := (true,false)
def H : Letter := (true,true)

def sig {Q : Type*} (M : machine Letter Q) (dead q : Q) (t : Trie) : Triple Q :=
  match t with
  | .one => (M.next q D,M.next q A,M.next q H)
  | .two => (M.next q A,M.next q H,dead)
  | .three => (M.next q H,dead,dead)

theorem c1_chan : channel c1 :=
  Or.inr ⟨D,[true],by decide,rfl⟩
theorem c2_chan : channel c2 :=
  Or.inr ⟨A,[true],by decide,rfl⟩
theorem c3_chan : channel c3 :=
  Or.inr ⟨H,[true],by decide,rfl⟩

def interpret {Q : Type*} (M : machine Letter Q) (x : Triple Q) (s : List Bool) : Lang :=
  if s=c1 then rightLang M x.1 else
  if s=c2 then rightLang M x.2.1 else
  if s=c3 then rightLang M x.2.2 else ∅

def emit {Q : Type*} (M : machine Letter Q) (x : Triple Q) : Bits :=
  joinChannels (interpret M x)

theorem emit_inj {Q : Type*} (M : machine Letter Q) (min : Function.Injective (rightLang M)) :
    Function.Injective (emit M) := by
  have sup (x : Triple Q) (s : List Bool) (h : ¬channel s) : interpret M x s=∅ := by
    have n1 : s≠c1 := fun e => h (e.symm ▸ c1_chan)
    have n2 : s≠c2 := fun e => h (e.symm ▸ c2_chan)
    have n3 : s≠c3 := fun e => h (e.symm ▸ c3_chan)
    simp [interpret,n1,n2,n3]
  intro x y eq
  have E := joinChannels_injective _ _ (sup x) (sup y) eq
  refine Prod.ext (min ?_) (Prod.ext (min ?_) (min ?_))
  · simpa [interpret, c1, c2, c3] using congrFun E c1
  · simpa [interpret, c1, c2, c3] using congrFun E c2
  · simpa [interpret, c1, c2, c3] using congrFun E c3

theorem emit_dead {Q : Type*} (M : machine Letter Q) (dead : Q) (h : rightLang M dead=∅) :
    emit M (dead,dead,dead)=∅ := by
  ext z
  constructor
  · rintro ⟨s,u,m,eq⟩
    simp [interpret,h] at m
  · simp

theorem emit_mem {Q : Type*} (M : machine Letter Q) (x : Triple Q) (z : List Bool) :
    z∈emit M x ↔ (∃ u∈rightLang M x.1,z=c1++enc u) ∨
        (∃ u∈rightLang M x.2.1,z=c2++enc u) ∨ (∃ u∈rightLang M x.2.2,z=c3++enc u) := by
  constructor
  · rintro ⟨s,u,h,rfl⟩
    by_cases e1 : s=c1
    · subst s
      exact Or.inl ⟨u,by simpa [interpret] using h,rfl⟩
    · by_cases e2 : s=c2
      · subst s
        exact Or.inr (Or.inl ⟨u,by simpa [interpret,e1] using h,rfl⟩)
      · by_cases e3 : s=c3
        · subst s
          exact Or.inr (Or.inr ⟨u,by simpa [interpret,e1,e2] using h,rfl⟩)
        · simp [interpret,e1,e2,e3] at h
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact ⟨c1,u,by simpa [interpret] using h,rfl⟩
    · exact ⟨c2,u,by simpa [interpret,c1,c2] using h,rfl⟩
    · exact ⟨c3,u,by simpa [interpret,c1,c2,c3] using h,rfl⟩

theorem emit_not_code {Q : Type*} (M : machine Letter Q) (x : Triple Q)
    (R : Lang) (live : (emit M x).Nonempty) :
    emit M x≠codeLang R := by
  rintro e
  obtain ⟨z,hz⟩ := live
  obtain ⟨u,hu,rfl⟩ := (show z∈codeLang R from e ▸ hz)
  rcases (emit_mem M x _).mp hz with ⟨v,h,p⟩|⟨v,h,p⟩|⟨v,h,p⟩
  · have E := (channel_concatenation_injective [] c1 u v (Or.inl rfl) c1_chan p).1
    contradiction
  · have E := (channel_concatenation_injective [] c2 u v (Or.inl rfl) c2_chan p).1
    contradiction
  · have E := (channel_concatenation_injective [] c3 u v (Or.inl rfl) c3_chan p).1
    contradiction

theorem read_suffix_case (a : Letter) (t : Trie) (s : List Bool) :
    word a=triePrefix t++s ↔ match t with
      | .one => (a=D ∧ s=c1) ∨ (a=A ∧ s=c2) ∨ (a=H ∧ s=c3)
      | .two => (a=A ∧ s=c1) ∨ (a=H ∧ s=c2)
      | .three => a=H ∧ s=c1 := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> cases t <;> simp [A,B,D,H,c1,c2,c3,triePrefix,word,eq_comm]

theorem partial_sig {Q : Type*} (M : machine Letter Q) (dead q : Q) (t : Trie)
    (h : rightLang M dead=∅) :
    sigLang (triePrefix t) (rightLang M q)=emit M (sig M dead q t) := by
  have step (a : Letter) (u : List Letter) :
      a::u∈rightLang M q ↔ u∈rightLang M (M.next q a) := Iff.rfl
  ext z
  rw [emit_mem]
  change (∃ a s u, word a=triePrefix t++s ∧ a::u∈rightLang M q ∧ z=s++enc u) ↔ _
  constructor
  · rintro ⟨a,s,u,e,mem,rfl⟩
    cases t with
    | one =>
      rcases (read_suffix_case a .one s).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨u,mem,rfl⟩
      · exact Or.inr (Or.inl ⟨u,mem,rfl⟩)
      · exact Or.inr (Or.inr ⟨u,mem,rfl⟩)
    | two =>
      rcases (read_suffix_case a .two s).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨u,mem,rfl⟩
      · exact Or.inr (Or.inl ⟨u,mem,rfl⟩)
    | three =>
      obtain ⟨rfl,rfl⟩ := (read_suffix_case a .three s).mp e
      exact Or.inl ⟨u,mem,rfl⟩
  · cases t with
    | one =>
      rintro (⟨u,mu,rfl⟩|⟨u,mu,rfl⟩|⟨u,mu,rfl⟩)
      · exact ⟨D,c1,u,rfl,mu,rfl⟩
      · exact ⟨A,c2,u,rfl,mu,rfl⟩
      · exact ⟨H,c3,u,rfl,mu,rfl⟩
    | two =>
      rintro (⟨u,mu,rfl⟩|⟨u,mu,rfl⟩|⟨u,mu,rfl⟩)
      · exact ⟨A,c1,u,rfl,mu,rfl⟩
      · exact ⟨H,c2,u,rfl,mu,rfl⟩
      · change u∈rightLang M dead at mu
        rw [h] at mu
        exact mu.elim
    | three =>
      rintro (⟨u,mu,rfl⟩|⟨u,mu,rfl⟩|⟨u,mu,rfl⟩)
      · exact ⟨H,c1,u,rfl,mu,rfl⟩
      · change u∈rightLang M dead at mu
        rw [h] at mu
        exact mu.elim
      · change u∈rightLang M dead at mu
        rw [h] at mu
        exact mu.elim

def trieSigs {Q : Type*} (M : machine Letter Q) (dead : Q) : Set (Triple Q) :=
  {x | ∃ q∈reached M, ∃ t, x=sig M dead q t}

theorem some_trie (p : List Bool) : incomplete p ↔ ∃ t, p=triePrefix t := by
  rw [incomplete_iff_frontier]
  constructor
  · simp only [ShortCodeResiduals.frontier,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact ⟨.one,rfl⟩
    · exact ⟨.two,rfl⟩
    · exact ⟨.three,rfl⟩
  · rintro ⟨t,rfl⟩
    cases t <;> decide

theorem code_inj : Function.Injective codeLang := by
  intro U V eq
  ext u
  constructor
  · intro h
    have H : enc u∈codeLang U := ⟨u,h,rfl⟩
    rw [eq] at H
    obtain ⟨v,hv,e⟩ := H
    simpa [enc_injective e] using hv
  · intro h
    have H : enc u∈codeLang V := ⟨u,h,rfl⟩
    rw [←eq] at H
    obtain ⟨v,hv,e⟩ := H
    simpa [enc_injective e] using hv

theorem count {Q : Type*} [Finite Q] (M : machine Letter Q)
    (dead : Q) (rd : dead∈reached M) (hd : rightLang M dead=∅)
    (min : Function.Injective (rightLang M)) :
    (residuals (codeLang (lang M))).ncard =
      (reached M).ncard+(trieSigs M dead \ {(dead,dead,dead)}).ncard := by
  have dead_mem : (∅ : Lang)∈residuals (lang M) := by
    rw [residuals_reached M]
    exact ⟨dead,rd,hd⟩
  have eq : residuals (codeLang (lang M)) =
      codeLang '' residuals (lang M) ∪ emit M '' (trieSigs M dead \ {(dead,dead,dead)}) := by
    rw [residuals_exact (lang M) dead_mem]
    ext R
    constructor
    · rintro (bound|⟨p,hp,U,hu,rfl⟩)
      · exact Or.inl bound
      · obtain ⟨t,rfl⟩ := (some_trie p).mp hp
        rw [residuals_reached M] at hu
        obtain ⟨q,hq,rfl⟩ := hu
        rw [partial_sig M dead q t hd]
        by_cases e : sig M dead q t=(dead,dead,dead)
        · rw [e,emit_dead M dead hd]
          exact Or.inl ⟨∅,dead_mem,by simp [codeLang]⟩
        · exact Or.inr ⟨_,⟨⟨q,hq,t,rfl⟩,e⟩,rfl⟩
    · rintro (bound|⟨x,⟨⟨q,hq,t,rfl⟩,_⟩,rfl⟩)
      · exact Or.inl bound
      · exact Or.inr ⟨triePrefix t,(some_trie _).mpr ⟨t,rfl⟩,rightLang M q,
          by rw [residuals_reached M]; exact ⟨q,hq,rfl⟩,(partial_sig M dead q t hd).symm⟩
  have disj : Disjoint (codeLang '' residuals (lang M))
      (emit M '' (trieSigs M dead \ {(dead,dead,dead)})) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨R,_,rfl⟩ ⟨x,⟨_,hx⟩,eq⟩
    have live : (emit M x).Nonempty := by
      by_contra! e
      have E : emit M x = emit M (dead,dead,dead) := by rw [e,emit_dead M dead hd]
      exact hx (emit_inj M min E)
    exact emit_not_code M x R live eq
  have f : (codeLang '' residuals (lang M)).Finite := by
    rw [residuals_reached M]
    exact ((Set.toFinite (reached M)).image _).image _
  rw [eq,Set.ncard_union_eq disj f ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ code_inj,Set.ncard_image_of_injective _ (emit_inj M min),
    residuals_reached M,Set.ncard_image_of_injective _ min]

end ShortCodeMachine
#print axioms ShortCodeMachine.count
