import FQHEResearch.PairedH04Relation
import FQHEResearch.PairedH04Components

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixNestedPolynomial
open FQHEResearch.JainSixNestedNativeRank
open FQHEResearch.JainSixLeadingProduct
open FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixNestedDelta
open FQHEResearch.JainSixSlice
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualResidualSupport
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainCalibrationSlices

variable {n : ℕ} (hn : 4 ≤ n)

open FQHEResearch.JainSixCoefficientFactor

theorem native_seven (q : ℕ) (hq : 0 < q) (M : ℝ) (e : Block n false →₀ ℕ)
    (he : e (seventh hn) = 6*q+3) :
    ∃ a : ℝ, ∀ d : Fin 6 →₀ ℕ, totalDegree6 d = sixDegree q →
      coeff (fullExp (by omega : 3 ≤ n) d e) (shiftedProjectedPolynomial n q M) =
        a * (commonLocalSum q (fun i => d i) 0 1 -
          6*(q:ℝ)*commonLocalSum q (fun i => d i) 1 0) := by
  let h3 : 3 ≤ n := by omega
  let m₀ := combineOutput h3 (fun _ => 0) (fun j => e j)
  let a := spectatorScalar hn false q M m₀
  let b := spectatorScalar hn true q M m₀
  have hm₀ : m₀ (seventh hn).val = 6*q+3 := (at_seventh hn 0 e).trans he
  have hr : (6*(q:ℝ)+3)*a + (M-1-6*(q:ℝ))*b = 0 := scalar_relation hn M m₀ hm₀
  refine ⟨a-b,?_⟩
  intro d hd
  let m := combineOutput h3 (fun i => d i) (fun j => e j)
  change coeff (exponentVector m) _ = _
  have hdeg : (∑ c : Fin 3 × Bool,m (prefixEmbed h3 c)) = 15*q+9 :=
    (six_prefix_total h3 _ _).trans hd
  rw [actual_six_coefficient_separation hq h3 M m hdeg]
  change separatedContribution (q:=q) (selectedSet false) M m +
    separatedContribution (q:=q) (selectedSet true) M m = _
  have ho : ∀ c,sixCols c = false → m c = m₀ c :=
    combine_outside h3 (fun i => d i) (fun _ => 0) (fun j => e j)
  rw [separatedContribution_common hn false M m, separatedContribution_common hn true M m,
    spectatorScalar_local hn false q M m m₀ ho, spectatorScalar_local hn true q M m m₀ ho,
    show JainSixInternalReindex.insideOutput h3 m = fun i => d i from combine_inside h3 _ _]
  simp only [Bool.false_eq_true, if_false, if_true]
  unfold a b at *
  linear_combination (commonLocalSum q (fun i => d i) 1 0) * hr

noncomputable def nativeDirection (q : ℕ) :=
  directionPoly q 0 1 - C (6*(q:ℝ))*directionPoly q 1 0

theorem native_slice (q : ℕ) (hq : 0 < q) (M : ℝ) (e : Block n false →₀ ℕ) :
    ∃ a : ℝ, slice e (leading hn q (shiftedProjectedPolynomial n q M)) =
      a • nativeDirection q := by
  by_cases he : e (seventh hn) = 6*q+3
  · obtain ⟨a,ha⟩ := native_seven hn q hq M e he
    refine ⟨a,?_⟩
    ext d
    simp only [slice_coeff,leading_coeff, he, true_and, coeff_smul,smul_eq_mul,
      nativeDirection, coeff_sub,coeff_C_mul,directionPoly_coeff]
    by_cases hd : totalDegree6 d = sixDegree q
    · simp only [if_pos hd,ha d hd]
    · simp [hd]
  · refine ⟨0,?_⟩
    ext d
    simp [slice_coeff,leading_coeff,he]

theorem native_rank (q : ℕ) (hq : 0 < q) (M : ℝ) :
    ∃ A : ExtPoly n, leading hn q (shiftedProjectedPolynomial n q M) =
      C A * MvPolynomial.map C (nativeDirection q) := by
  let U := nativeDirection q
  let P := leading hn q (shiftedProjectedPolynomial n q M)
  have h (e : Block n false →₀ ℕ) : ∃ a : ℝ, ∀ d,
      coeff e (coeff d P) = a * coeff d U := by
    obtain ⟨a,ha⟩ := native_slice hn q hq M e
    exact ⟨a,fun d => by rw [← slice_coeff,ha,coeff_smul]; rfl⟩
  by_cases hu : U = 0
  · refine ⟨0,?_⟩
    change P = C 0 * MvPolynomial.map C U
    rw [map_zero,zero_mul]
    ext d e
    obtain ⟨a,ha⟩ := h e
    rw [ha,hu,coeff_zero,coeff_zero,coeff_zero,mul_zero]
  obtain ⟨d,hd⟩ : ∃ d,coeff d U ≠ 0 := by
    by_contra! hz
    exact hu (MvPolynomial.ext _ _ fun i => by rw [hz,coeff_zero])
  refine ⟨C (coeff d U)⁻¹ * coeff d P,?_⟩
  change P = C _ * MvPolynomial.map C U
  ext i e
  obtain ⟨a,ha⟩ := h e
  rw [coeff_C_mul,coeff_map,mul_comm _ (C (coeff i U)),coeff_C_mul,coeff_C_mul,ha,ha]
  field_simp
  ring

end FQHEResearch.PairedH04
