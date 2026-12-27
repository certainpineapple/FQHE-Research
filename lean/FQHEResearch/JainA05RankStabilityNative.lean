import FQHEResearch.JainA05RankStabilityNativeRows
import FQHEResearch.JainA01OriginalHamiltonian

/-! Paper I, §11. Actual closed-shell Jain input and the local
row span of all exterior monomial coefficients. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowPermutation JainA02RelativeIdeal
open JainActualDifferentialProjection JainA02ActualSingletLink JainA02TargetClusterOrder
open JainActualPartial JainVandermondeExpansion JainOrderedParticle JainElectronicGlobalChain
open JainUnshiftedProjected JainA02OriginalEq13 JainA01OriginalHamiltonian

variable {p k q r : ℕ}

theorem unshifted_localDet (t p : ℕ) (M : ℝ) :
    particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial (t+1) p M)) =
      localDet (q := 2*t+1) p (nativeRow (M : ℂ) ∘ (particleEquiv (t+1)).symm) := by
  have hv := actual_Delta_transport t
  have hm : MvPolynomial.map Complex.ofRealHom (orderedVandermonde (t+1)) =
      orderedVanderR (R:=ℂ) (t+1) := by
    unfold orderedVandermonde orderedVanderR
    simp only [map_prod,map_sub,MvPolynomial.map_X]
  rw [hm, ← charged_eq_Delta] at hv
  rw [actual_unshifted_operatorDet, hv]
  have he : JainA02ActualSingletRows.physicalRow (t:=t) (M : ℂ) =
      (fun a i => localRow (nativeRow (M : ℂ) a) (particleIndex i)) :=
    funext fun b => funext fun c => nativeRow_physical _ b c
  rw [he]
  exact operatorDet_reindex (N := 2*t+1) (particleEquiv (t+1)) (nativeRow (M : ℂ)) p
    (fullList (t+1)) (fullList_nodup _) (by simp [fullList])

theorem physicalNative_U (k p : ℕ) : physicalNative k p ∈ U (N k) p := by
  unfold physicalNative
  rw [unshifted_localDet]
  exact localDet_mem _ _

theorem physicalNative_coefficient (e : Split (N k) q r) (d : Exp q) (hp : 1 ≤ p) :
    coefficient e d (physicalNative k p) ∈ U r p :=
  coefficient_U e d hp (physicalNative_U k p)

/-- Forward inclusion for every split, including the one-particle
case, with no lower bound on the shell size. -/
theorem physicalNative_slice_le (e : Split (N k) q r) (t : ℕ) (hp : 1 ≤ p) :
    Submodule.span ℂ (Set.range (slice t (separate e (physicalNative k p)))) ≤ Ugrade r p t :=
  slice_span_le e t hp (physicalNative_U k p)

/-- The converse here depends on the Slater / cross-factor identity
stated as TensorExpansion, independently of all rank arguments. -/
theorem physicalNative_slice_of_expansion {M : Type*} [Fintype M]
    (e : Split (N k) q r) (t L : ℕ) (hp : 1 ≤ p)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1)
    (hn : (p+1)*(r+1) + L + 2 ≤ k+3) (parts : M → List ℕ+)
    (he : TensorExpansion p t L (separate e (physicalNative k p)) parts (k+3)) :
    Submodule.span ℂ (Set.range (slice t (separate e (physicalNative k p)))) = Ugrade r p t := by
  have hq := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, N] at hq
  exact slice_span_of_expansion t L hp hL hn (by omega) _ parts he

end FQHEResearch.JainA05RankStability.Exterior
