import FQHEResearch.ChargedB02QPAllTrimerInjectivity
import FQHEResearch.ChargedB02QPAffineQuadraticRow

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPOriginalP (n : ℕ) : ℂ := ((2*(2*n-1):ℕ):ℂ)

theorem chargedQPOriginal_weight_ne (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    ((2*d:ℕ):ℂ)*(9/11)+((n-3*d:ℕ):ℂ)*(1/2)≠chargedQPOriginalP n := by
  have hn0 : 1≤2*n := by omega
  have hreal : ((2*d:ℕ):ℝ)*(9/11)+((n-3*d:ℕ):ℝ)*(1/2)<
      ((2*(2*n-1):ℕ):ℝ) := by
    have hp := chargedB02QP_weight_sum_lt n d hd hn
    have hcast : ((2*(2*n-1):ℕ):ℝ)=4*(n:ℝ)-2 := by
      simp only [Nat.cast_mul,Nat.cast_sub hn0,Nat.cast_one,Nat.cast_ofNat]
      ring
    rw [hcast]
    exact hp
  intro he
  have hc :
      (((((2*d:ℕ):ℝ)*(9/11)+((n-3*d:ℕ):ℝ)*(1/2)):ℝ):ℂ)=
        ((((2*(2*n-1):ℕ):ℝ)):ℂ) := by
    push_cast
    simpa only [chargedQPOriginalP,Nat.cast_mul,Nat.cast_ofNat] using he
  exact (ne_of_lt hreal) (Complex.ofReal_injective hc)

/-- Literal original n≥3d, d≥1 occupation counts and injection, both
nonzero-pair and entirely-trimer branches; P=2(2n−1), low count n−d,
highest shell dimension n+3−d, occupation 2d. The arbitrary high A/B
components are allowed because they cancel in the actual Eq9 readout. -/
theorem chargedB02_QP_original_branches (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (Ahi Bhi : Fin (n+3-d)→ℂ[X]) :
    let P := chargedQPOriginalP n
    (n=3*d →
      Function.Injective (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) ∧
    (3*d<n →
      Function.Injective (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) := by
  dsimp only
  have hp := chargedQPOriginal_weight_ne n d hd hn
  constructor
  · intro he
    have hc : (2*d-1)+1=2*d := by omega
    have hc' : 1+(2*d-1)=2*d := by omega
    have hP : (((2*d-1)+1:ℕ):ℂ)*(9/11)≠chargedQPOriginalP n := by
      rw [hc]
      intro hh
      apply hp
      rw [show n-3*d=0 by omega,Nat.cast_zero,zero_mul,add_zero,hh]
    refine ⟨chargedQPAllTrimerProjection_injective _ _ _ Ahi Bhi hP,?_⟩
    rw [chargedQPAllTrimerProjection_finrank _ _ _ Ahi Bhi hP,hc']
  · intro he
    have hc : (n-3*d-1)+1=n-3*d := by omega
    have hP : ((2*d:ℕ):ℂ)*(9/11)+(((n-3*d-1)+1:ℕ):ℂ)*(1/2)≠chargedQPOriginalP n := by
      rw [hc]
      exact hp
    refine ⟨chargedQPTrimerPairProjection_injective _ _ _ _ Ahi Bhi hP,?_⟩
    rw [chargedQPTrimerPairProjection_finrank _ _ _ _ Ahi Bhi hP,Nat.zero_add]

/-- Actual original physical counts, including the two lower filled
shells and their sum, total particle count, and exact third-shell
dimension and occupied rows. -/
theorem chargedQPOriginal_counts (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    let m := n-2-d
    m+1=n-d-1 ∧ m+3=n-d+1 ∧ (m+1)+(m+3)=2*(n-d) ∧
    m+5=n+3-d ∧ 3*(2*d)+2*(n-3*d)=2*n := by
  dsimp only
  omega

/-- Actual highest-C coordinate basis can be realized by bounded
three-component physical row polynomials, exactly m+2 homogeneous
degree. This is a genuine consequence of highest-C surjectivity,
not an assumed third-shell row representation. -/
theorem chargedQPPhysicalHighBasis_exists (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    ∃ F0 F1 F2 : Fin (n+3-d)→ℂ[X],∀ i,
      chargedCoeffBound ((n-2-d)+3) (F0 i) ∧
      chargedCoeffBound ((n-2-d)+3) (F1 i) ∧
      chargedCoeffBound ((n-2-d)+3) (F2 i) ∧
      chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val := by
  classical
  let k := (n-2-d)+2
  have hk : 1≤k := by omega
  have ha : k+3=n+3-d := by dsimp only [k]; omega
  have h (i : Fin (n+3-d)) :
      ∃ F0 F1 F2 : ℂ[X],chargedCoeffBound (k+1) F0 ∧
        chargedCoeffBound (k+1) F1 ∧ chargedCoeffBound (k+1) F2 ∧
        chargedB02HighestC F0 F1 F2=X^i.val := by
    apply chargedB02HighestC_surjective k hk
    intro j hj
    have hi := i.isLt
    have hne : i.val≠j := by omega
    simp [coeff_X_pow,hne,Ne.symm hne]
  choose F0 F1 F2 hF using h
  exact ⟨F0,F1,F2,hF⟩

/-- Row coefficients of normalized physical high components, in the
actual preprojection holomorphic degree M=P_s+m+2. -/
noncomputable def chargedQPOriginalHighA (n d : ℕ)
    (F0 F1 F2 : Fin (n+3-d)→ℂ[X]) : Fin (n+3-d)→ℂ[X] :=
  fun i=>chargedQPSecondPhysicalA (chargedQPOriginalP n+(((n-2-d)+2:ℕ):ℂ)) (F0 i) (F1 i) (F2 i)

noncomputable def chargedQPOriginalHighB (n d : ℕ)
    (F0 F1 F2 : Fin (n+3-d)→ℂ[X]) : Fin (n+3-d)→ℂ[X] :=
  fun i=>chargedQPSecondPhysicalB (chargedQPOriginalP n+(((n-2-d)+2:ℕ):ℂ)) (F0 i) (F1 i) (F2 i)

/-- The selected monomial-C row is literally the normalized action
of the three physical quadratic-conjugate components on every
univariate Jastrow slice, not just a coefficient-space convention. -/
theorem chargedQPOriginalHighRow_action (n d : ℕ)
    (F0 F1 F2 : Fin (n+3-d)→ℂ[X])
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val)
    (i : Fin (n+3-d)) (H : ℂ[X]) :
    let M := chargedQPOriginalP n+(((n-2-d)+2:ℕ):ℂ)
    chargedQPAffineUU M (F0 i*H)+chargedQPAffineUV M (F1 i*H)+chargedQPAffineVV (F2 i*H)=
      chargedQPOriginalHighA n d F0 F1 F2 i*H+
      chargedQPOriginalHighB n d F0 F1 F2 i*H.derivative+
      X^i.val*H.derivative.derivative := by
  dsimp only
  rw [chargedQPSecondPhysicalRow_expand,hC] <;> rfl

/-- Physical high-row lift specialization of the original whole
projection injection and dimension, with actual highest C and A/B
given by homogeneous derivative product rule. -/
theorem chargedB02_QP_original_physical_lifts (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (F0 F1 F2 : Fin (n+3-d)→ℂ[X])
    (hC : ∀ i,chargedB02HighestC (F0 i) (F1 i) (F2 i)=X^i.val) :
    let P := chargedQPOriginalP n
    let Ahi := chargedQPOriginalHighA n d F0 F1 F2
    let Bhi := chargedQPOriginalHighB n d F0 F1 F2
    (n=3*d →
      Function.Injective (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) ∧
    (3*d<n →
      Function.Injective (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) :=
  chargedB02_QP_original_branches n d hd hn
    (chargedQPOriginalHighA n d F0 F1 F2) (chargedQPOriginalHighB n d F0 F1 F2)

end FQHEResearch
