import FQHEResearch.ChargedB06ChartRange
import FQHEResearch.JainA05LocalKernel
import FQHEResearch.JainA02TargetClusterOrder

/-! Restore Δ^(p−1) on actual chart polynomials. The common raising
operator kills this multiplier. All cluster bounds then hold at
arbitrary centers, with the physical cutoffs of Paper I. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalDelta
open JainA02RelativeOrderExact JainA02HighestWeightDegree JainA02GlobalRaise
open JainA02SingletRelative JainA02CenteredCoordinates JainA02TargetClusterOrder
open JainA05LocalKernel JainA02PhysicalH0 JainA08Occupation

variable {n f D p : ℕ} {v : P n}

noncomputable def dress (n p : ℕ) : P n →ₗ[ℂ] P n :=
  LinearMap.mul ℂ (P n) ((Delta n)^(p-1))

theorem dress_injective (n p : ℕ) : Function.Injective (dress n p) := by
  letI : NoZeroDivisors (P n) := finiteMvPolynomial_noZeroDivisors ℂ _
  exact fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ (Delta_ne n)) h

theorem dress_raising (p : ℕ) (v : P n) :
    globalRaise (dress n p v) = dress n p (globalRaise v) := by
  have h : globalRaise (Delta n) = 0 :=
    globalRaise_prod_zero _ _ (fun _ _ => globalRaise_diff _ _)
  change globalRaise (Delta n ^ (p-1) * v) = Delta n ^ (p-1) * _
  rw [globalRaise_mul, globalRaise_pow_zero _ h, zero_mul, zero_add]

theorem Leading.raising (h : Leading f D v) : globalRaise v = 0 := by
  simpa only [globalRaise, clusterRaise, vectorField, pow_zero, one_mul] using h.raise

theorem Leading.relative (h : Leading f D v) (S : Finset (Fin (n+1))) (o : Fin (n+1))
    (ho : o ∈ S) : v ∈ relativeIdeal o S (lower S.card) := by
  apply origin_order_to_relative S o ho _ h.raising
  intro a ha
  have hm := (h.support a ha).order S ⟨o,ho⟩
  rw [show 1+S.card-1 = S.card by omega, Nat.sub_self, Nat.zero_add] at hm
  exact hm

theorem Leading.statistics (h : Leading f D v) (p : ℕ) : Statistics p (dress n p v) := by
  intro σ
  change rename σ (Delta n ^ (p-1) * v) = _ * (Delta n ^ (p-1) * v)
  rw [map_mul, map_pow, Delta_rename, h.sym, mul_pow, mul_assoc]

theorem Leading.dressed_order (h : Leading f D v) (p : ℕ) (S : Finset (Fin (n+1)))
    (o : Fin (n+1)) (ho : o ∈ S) :
    dress n p v ∈ relativeIdeal o S ((p-1)*S.card.choose 2 + lower S.card) :=
  relative_mul S o _ _ _ _ (Delta_pow_relative_order S o ho _) (h.relative S o ho)

theorem Leading.local (h : Leading f D v) (hp : 1 ≤ p) : dress n p v ∈ K n p := by
  refine ⟨h.statistics p, ?_⟩
  intro S hs o ho
  have hh := h.dressed_order p S o ho
  have hb := (Finset.mem_filter.mp hs).2
  have he : (p-1)*S.card.choose 2 + lower S.card = cutoff p S.card := by
    generalize S.card = k at hb ⊢
    obtain ⟨hl,hu⟩ := hb
    interval_cases k <;> norm_num [Nat.choose, lower, cutoff] <;> omega
  rwa [he] at hh

theorem dress_flux (hv : v ∈ FluxSpace n f) (p : ℕ) :
    dress n p v ∈ FluxSpace n ((p-1)*n+f) := by
  by_cases h : v = 0
  · rw [h, map_zero]; exact Submodule.zero_mem _
  intro i
  rw [quotient_degree (p := p) (f := dress n p v) (Q := v) rfl h i]
  exact Nat.add_le_add_left (hv i) _

end FQHEResearch.ChargedB06
