import FQHEResearch.JainA02GroupingShiftBridge
import FQHEResearch.JainA02Eq14Factors

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq15CenterFactor
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02GroupShift
open FQHEResearch.JainA02ShiftBinomialActual
open FQHEResearch.JainA02BinomialVanishing

/-- Coefficient-ring extension commutes with actual shift
evaluation; checked on all polynomial generators. -/
theorem shift_map {I R K : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] [CommRing K] (f : R→+*K) (S : Finset I) (P : MvPolynomial I R) :
    selectShift S (MvPolynomial.map f P)=Polynomial.map f (selectShift S P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [selectShift]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P i hP =>
    simp only [map_mul,hP]
    congr 1
    by_cases h : i∈S <;> simp [selectShift,h]

theorem map_rename_commute {I R K : Type*} [CommRing R] [CommRing K]
    (f : R→+*K) (σ : I→I) (P : MvPolynomial I R) :
    MvPolynomial.rename σ (MvPolynomial.map f P)=MvPolynomial.map f (MvPolynomial.rename σ P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P i hP => simp [map_mul,hP]

theorem unionBlock_card {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b) :
    Fintype.card (UnionBlock g a b)=size g a+size g b := by
  classical
  let e : UnionBlock g a b ≃ {i // i∈fiber g a∪fiber g b} :=
    Equiv.subtypeEquivRight (fun i=>by simp [fiber])
  rw [Fintype.card_congr e,Fintype.card_coe,Finset.card_union_of_disjoint (fibers_disjoint g a b hne)]
  rfl

theorem resplit_original {k : ℕ} (g : Fin k→Fin k) (a b : Fin k) (hne : a≠b) :
    resplit g a b (extendSubset (Finset.univ.filter (fun j : UnionBlock g a b=>g j.val=b)))=g := by
  classical
  funext i
  by_cases h : g i=a∨g i=b
  · let j : UnionBlock g a b := ⟨i,h⟩
    have he : i∈extendSubset (Finset.univ.filter (fun j : UnionBlock g a b=>g j.val=b)) ↔ g i=b := by
      change j.val∈extendSubset _ ↔ _
      rw [extendSubset_mem]
      simp [j]
    rcases h with ha|hb
    · have hn : g i≠b := ha ▸ hne
      simp [resplit,ha,he,hn,hne]
    · simp [resplit,hb,he]
  · simp [resplit,h]

/-- Actual first Eq15 factor for maximal nonzero grouping.
Uses full physical centered polynomial and true center
permutation symmetry, and the previously proved root-count
argument on the fraction field of spectator polynomials.
No arbitrary coefficient function or assumed order is used. -/
theorem Eq15_center_pair_dvd {k s : ℕ} (P : RPoly k s)
    (hP : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P)
    (g : Fin k→Fin k)
    (hmax : ∀ g',restriction g' P≠0→score g'≤score g)
    (a b : Fin k) (hne : a≠b) (hAB : size g b≤size g a) :
    (MvPolynomial.X (Sum.inl b)-MvPolynomial.X (Sum.inl a) : RPoly k s)^(2*size g b)∣
      restriction g P := by
  classical
  let R := RPoly k s
  letI : NoZeroDivisors R := rpoly_noZeroDivisors k s
  letI : IsDomain R := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  letI : CharZero R := ⟨fun a b hab=> by
    apply (Nat.cast_injective (R:=ℂ))
    simpa only [map_natCast] using congrArg (MvPolynomial.constantCoeff : R→+*ℂ) hab⟩
  let K := FractionRing R
  let C₀ : R→+*K := algebraMap R K
  let Q := MvPolynomial.map C₀ (centeredMap g a b P)
  let A := size g a
  let B := size g b
  have hC : Function.Injective C₀ := IsFractionRing.injective R K
  letI : CharZero K := ⟨fun a b hab=> by
    apply (Nat.cast_injective (R:=R))
    apply hC
    simpa only [map_natCast] using hab⟩
  have hQ (σ : Equiv.Perm (UnionBlock g a b)) : MvPolynomial.rename σ Q=Q := by
    unfold Q
    rw [map_rename_commute,centered_symmetric g a b P hP]
  have hz (u : ℕ) (hu : u∈forbiddenSplits A B) :
      ∃ S : Finset (UnionBlock g a b),S.card=u ∧ selectShift S Q=0 := by
    have hle : u≤A+B := by
      simp only [forbiddenSplits,Finset.mem_union,Finset.mem_range,Finset.mem_image] at hu
      rcases hu with hu|⟨j,hj,he⟩ <;> omega
    have hcard : u≤(Finset.univ : Finset (UnionBlock g a b)).card := by
      rw [Finset.card_univ,unionBlock_card g a b hne]
      exact hle
    obtain ⟨S,hS,hcardS⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S,hcardS,?_⟩
    have hUcard : (extendSubset S).card=u := by simp [extendSubset,hcardS]
    have hU : (extendSubset S).card∈forbiddenSplits A B := by rwa [hUcard]
    have hzero := maximal_resplit_zero P g hmax a b hne hAB (extendSubset S) (extendSubset_subset S) hU
    unfold Q
    rw [shift_map,shift_resplit_exact g a b hne S P,hzero]
    exact Polynomial.map_zero C₀
  let S : Finset (UnionBlock g a b) := Finset.univ.filter (fun j=>g j.val=b)
  have hlow (r : ℕ) (hr : r<2*B) : (groupShift a b (restriction g P)).coeff r=0 := by
    have hh := actual_low_order_shift_zero A B hAB Q hQ hz S r hr
    unfold Q at hh
    rw [shift_map,shift_resplit_exact g a b hne S P] at hh
    unfold S at hh
    rw [resplit_original g a b hne,Polynomial.coeff_map] at hh
    apply hC
    simpa only [map_zero] using hh
  have hd : (Polynomial.X : Polynomial R)^(2*B)∣groupShift a b (restriction g P) :=
    Polynomial.X_pow_dvd_iff.mpr hlow
  obtain ⟨T,hT⟩ := hd
  refine ⟨undoGroupShift a b T,?_⟩
  have he := congrArg (undoGroupShift a b) hT
  rw [undo_groupShift,map_mul,map_pow] at he
  simpa [undoGroupShift] using he

end FQHEResearch.JainA02Eq15CenterFactor
