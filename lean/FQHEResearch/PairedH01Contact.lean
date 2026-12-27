import FQHEResearch.PairedH01Labels
import FQHEResearch.PairedH01Cancellation
import FQHEResearch.PairedH01Nonzero
import FQHEResearch.PairedH01Upper

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainActualPartial

variable (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0)

theorem paired_label (m : Block (k+3) false → ℕ) (a b : Bool) :
    coeffW k p m a b (pairedState k p hp hk) = coeff (label k p m a b) (paired k p) := by
  rw [coeffW_fullLabel, ← paired_transport k p hp hk]
  exact (coeff_rename_exact (particleEquiv (k+3)) _ _).symm

theorem paired_A (m : Block (k+3) false → ℕ) :
    measureA k p m (pairedState k p hp hk) = 0 := by
  let e : Fin 5 ↪ Fin (N k+1) :=
    ⟨fun i => site k i.castSucc, fun _ _ he => Fin.ext (congrArg (fun i : Fin 6 => i.val) (site_inj k he))⟩
  let S := Finset.univ.map e
  have hs : S.card = 5 := by simp [S]
  have hd : subsetDegree S (label k p m false false) = 10*p+1 := by
    unfold subsetDegree S
    rw [Finset.sum_map]
    change (∑ i : Fin 5, label k p m false false (site k i.castSucc)) = _
    simp only [label_site, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change 0 + ((p-1) + ((2*p+0) + ((3*p+1-0) + (4*p+1+0)))) = 10*p+1
    omega
  rw [measureA, paired_label, paired, coeff_sum]
  apply Finset.sum_eq_zero
  intro I _
  apply not_ne_iff.mp
  intro hn
  have h := term_five p hp I hs _ hn
  omega

theorem paired_C (m : Block (k+3) false → ℕ) :
    measureC k p m (pairedState k p hp hk) = 0 := by
  let S : Finset (Fin (N k+1)) := {site k 0,site k 1}
  obtain ⟨d,h₀,h₁,hd₀,hd₁,hda,hdb⟩ := split_labels k p m
  have hs : S.card = 2 := by norm_num [S, (site_inj k).eq_iff]
  have ha : site k 2 ∉ S := by simp [S, (site_inj k).eq_iff]
  have hb : site k 3 ∉ S := by simp [S, (site_inj k).eq_iff]
  have hab : (site k 2).val < (site k 3).val := by change 2 < 3; decide
  have hd : subsetDegree S d = p-1 := by simp [S, subsetDegree, (site_inj k).eq_iff, hd₀, hd₁]
  simp only [measureC, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, paired_A, mul_zero, sub_zero, paired_label, h₀, h₁]
  rw [paired, coeff_sum, coeff_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun I _ => term_cancel p hp I hs ha hb hab d hd hda hdb

theorem paired_both :
    pairedState k p hp hk ∈ kernel k p critical ∧ pairedState k p hp hk ∈ kernel k p none := by
  have hb : beta critical = 0 := by norm_num [critical, beta]
  constructor <;> apply (kernel_iff _ _ _ _).mpr <;> intro m
  · simp [row, paired_A, paired_C, hb]
  · simp [row, alpha, beta, paired_C]

theorem paired_infinity :
    kernel k p none = Submodule.span ℂ {pairedState k p hp hk} := by
  letI := finiteW k p hp
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (paired_both k p hp hk).2
  · rw [finrank_span_singleton (pairedState_ne k p hp hk)]
    exact upper_one k p hp none (by simp [coexist, critical])

end FQHEResearch.PairedH01
