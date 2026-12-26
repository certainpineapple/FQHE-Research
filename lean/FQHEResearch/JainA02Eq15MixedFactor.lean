import FQHEResearch.JainA02GroupingShiftBridge
import FQHEResearch.JainA02MixedVanishing

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15MixedFactor
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02MixedVanishing
open FQHEResearch.JainA02GroupShift

abbrev GroupBlock {k : ℕ} (g : Fin k→Fin k) (a : Fin k) := {i : Fin k//g i=a}

/-- The actual residual five-point coincidence map sends two
center labels to one remaining singleton, keeping all other
variables independent. -/
def collapseCenterPair {k s : ℕ} (i j : Fin k) (t : Fin s) :
    Fin k⊕Fin s→Fin k⊕Fin s
  | Sum.inl l=>if l=i∨l=j then Sum.inr t else Sum.inl l
  | Sum.inr r=>Sum.inr r

/-- True expansion of every center in one group around the
chosen singleton coordinate, with independent offsets. -/
noncomputable def mixedCentered {k s : ℕ} (g : Fin k→Fin k) (a : Fin k) (t : Fin s) :
    RPoly k s→+*MvPolynomial (GroupBlock g a) (RPoly k s) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun x=>match x with
      | Sum.inl i=>if hi : g i=a then
          MvPolynomial.C (MvPolynomial.X (Sum.inr t))+MvPolynomial.X ⟨i,hi⟩
        else MvPolynomial.C (MvPolynomial.X (Sum.inl (g i)))
      | Sum.inr j=>MvPolynomial.C (MvPolynomial.X (Sum.inr j)))

/-- Two offsets zero is exactly the residual five-particle
coincidence specialization before the common-group expansion. -/
theorem mixed_kill_pair {k s : ℕ} (g : Fin k→Fin k) (a : Fin k) (t : Fin s)
    (i j : GroupBlock g a) (P : RPoly k s) :
    killPair i j (mixedCentered g a t P)=
      mixedCentered g a t (MvPolynomial.rename (collapseCenterPair i.val j.val t) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [killPair,mixedCentered]
  | add F G hF hG => simp [map_add,hF,hG]
  | mul_X F u hF =>
    simp only [map_mul,hF]
    congr 1
    cases u with
    | inr u=>simp [killPair,mixedCentered,collapseCenterPair]
    | inl u=>
      by_cases hu : u=i.val∨u=j.val
      · rcases hu with h|h <;> subst u <;> simp [killPair,mixedCentered,collapseCenterPair,i.prop,j.prop]
      · by_cases h : g u=a
        · have hne : (⟨u,h⟩ : GroupBlock g a)≠i ∧ (⟨u,h⟩ : GroupBlock g a)≠j := by
            constructor <;> intro he <;> apply hu
            · exact Or.inl (congrArg Subtype.val he)
            · exact Or.inr (congrArg Subtype.val he)
          simp [killPair,mixedCentered,collapseCenterPair,h,hu,hne]
        · simp [killPair,mixedCentered,collapseCenterPair,h,hu]

/-- Generic displacement of one grouped variable relative
to another (center or singleton), with an exact ring inverse
on the image. -/
noncomputable def differenceShift {k s : ℕ} (u v : Fin k⊕Fin s) :
    RPoly k s→+*Polynomial (RPoly k s) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i=>if i=v then Polynomial.C (MvPolynomial.X u)+Polynomial.X
      else Polynomial.C (MvPolynomial.X i))

noncomputable def undoDifferenceShift {k s : ℕ} (u v : Fin k⊕Fin s) :
    Polynomial (RPoly k s)→+*RPoly k s :=
  Polynomial.eval₂RingHom (RingHom.id _) (MvPolynomial.X v-MvPolynomial.X u)

theorem undo_differenceShift {k s : ℕ} (u v : Fin k⊕Fin s) (P : RPoly k s) :
    undoDifferenceShift u v (differenceShift u v P)=P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [undoDifferenceShift,differenceShift]
  | add F G hF hG => simp [map_add,hF,hG]
  | mul_X F i hF =>
    simp only [map_mul,hF]
    congr 1
    by_cases h : i=v
    · subst i
      simp [undoDifferenceShift,differenceShift] <;> ring
    · simp [undoDifferenceShift,differenceShift,h]

/-- The actual all-group offset shift is exactly shift of the
grouped physical polynomial relative to the chosen singleton. -/
theorem mixed_common_shift_exact {k s : ℕ} (g : Fin k→Fin k) (a : Fin k) (t : Fin s)
    (P : RPoly k s) :
    selectShift Finset.univ (mixedCentered g a t P)=
      differenceShift (Sum.inr t) (Sum.inl a) (restriction g P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [selectShift,mixedCentered,differenceShift,restriction]
  | add F G hF hG =>
    simp only [map_add,hF,hG]
    unfold restriction
    rw [map_add,map_add]
  | mul_X F i hF =>
    simp only [map_mul,hF]
    congr 1
    cases i with
    | inr i=>simp [selectShift,mixedCentered,differenceShift,restriction]
    | inl i=>
      by_cases h : g i=a <;> simp [selectShift,mixedCentered,differenceShift,restriction,h]

theorem groupBlock_card {k : ℕ} (g : Fin k→Fin k) (a : Fin k) :
    Fintype.card (GroupBlock g a)=size g a := by
  classical
  let e : GroupBlock g a ≃ {i // i∈fiber g a} := Equiv.subtypeEquivRight (fun i=>by simp [fiber])
  rw [Fintype.card_congr e,Fintype.card_coe]
  rfl

/-- Literal second Eq15 power (W_a−z_t)^(a_size−1) for the
actual grouped residual, from the true five-body coincidence
of the residual T. No rank or factor assumption. -/
theorem Eq15_mixed_dvd {k s : ℕ} (P : RPoly k s)
    (hP : ∀ i j : Fin k,i≠j→∀ t : Fin s,
      MvPolynomial.rename (collapseCenterPair i j t) P=0)
    (g : Fin k→Fin k) (a : Fin k) (t : Fin s) :
    (MvPolynomial.X (Sum.inl a)-MvPolynomial.X (Sum.inr t) : RPoly k s)^(size g a-1)∣restriction g P := by
  classical
  have hk (i j : GroupBlock g a) (hne : i≠j) : killPair i j (mixedCentered g a t P)=0 := by
    rw [mixed_kill_pair,hP i.val j.val (fun h=>hne (Subtype.ext h)) t,map_zero]
  have hd := mixed_common_shift_dvd (mixedCentered g a t P) hk
  rw [groupBlock_card,mixed_common_shift_exact] at hd
  obtain ⟨T,hT⟩ := hd
  refine ⟨undoDifferenceShift (Sum.inr t) (Sum.inl a) T,?_⟩
  have hh := congrArg (undoDifferenceShift (Sum.inr t) (Sum.inl a)) hT
  rw [undo_differenceShift,map_mul,map_pow] at hh
  simpa [undoDifferenceShift] using hh

end FQHEResearch.JainA02Eq15MixedFactor
