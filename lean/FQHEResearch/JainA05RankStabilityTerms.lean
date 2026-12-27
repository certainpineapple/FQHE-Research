import FQHEResearch.JainA05RankStabilityAdjusted

/-! Paper I, §11. Actual separated terms of the Slater expansion
at fixed cross degree, before evaluating either exterior action. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA02RelativeIdeal

variable {N q r p d L : ℕ}

theorem mixedDet_split (e : Split N q r) (R : Fin (N+1) → Row)
    (L d : ℕ) (F : P q) (G : P r) (a : Exp q) :
    coefficient e a (mixedDet e L d R (rename (outIdx e) F * rename (inIdx e) G)) =
    layoutPhase e • ∑ S : BlockRows (N+1) (r+1), orientation S.val •
      coeff a (detOn (adjusted L d ∘ R ∘ outside e S) F) • detOn (R ∘ inside S) G := by
  let A (σ : Perm (Fin (N+1))) := mixed e L d (R ∘ σ)
  have hi (σ) : A σ ∘ inIdx e = (R ∘ σ) ∘ inIdx e := by
    funext i
    simp [A, mixed, inIdx]
  have ho (σ) : A σ ∘ outIdx e = ((adjusted L d ∘ R) ∘ σ) ∘ outIdx e := by
    funext i
    simp [A, mixed, outIdx]
  rw [mixedDet, LinearMap.sum_apply]
  change coefficient e a (∑ σ, parity σ •
    sweepRows (rename (outIdx e) F * rename (inIdx e) G) (A σ)) = _
  rw [assigned_split e R _ A hi ho, map_smul, map_sum]
  exact congrArg (layoutPhase e • ·) (Finset.sum_congr rfl fun S _ => by
    rw [map_smul, coefficient_pure]; rfl)

noncomputable def inWord (r p : ℕ) (u : List ℕ+) : P r :=
  powerWord X u * chargedVandermonde^p

noncomputable def outWord (q s p : ℕ) (u : List ℕ+) : P q :=
  (W q^(p*s) * powerWord (except X) u) * chargedVandermonde^p

noncomputable def degreeInput (e : Split N q r) (p d : ℕ) : P N :=
  (rename (outIdx e) ((chargedVandermonde : P q)^p) *
    rename (inIdx e) ((chargedVandermonde : P r)^p)) * (K e p).coeff d

theorem degreeInput_expansion (e : Split N q r) (hp : 1 ≤ p) (d : ℕ) :
    rename (outIdx e) (W q ^ d) * degreeInput e p d =
      ∑ u ∈ compositions d, amplitude p u •
        (rename (outIdx e) (outWord q (r+1) p u) * rename (inIdx e) (inWord r p u)) := by
  rw [degreeInput, mul_left_comm, K_expansion _ _ _ hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_smul_comm, outWord, inWord]
  simp only [map_mul]
  congr 1
  ring

theorem degreeInput_sum (e : Split N q r) (p : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ (chargedVandermonde : P N)^p =
      c • ∑ d ∈ (K e p).support, degreeInput e p d := by
  obtain ⟨c,hc,he⟩ := jastrow_split e p
  rw [K_sum, Finset.mul_sum] at he
  exact ⟨c,hc,he⟩

theorem cleared_degree (e : Split N q r) (R : Fin (N+1) → Row)
    (hp : 1 ≤ p) (h : d < L) (a : Exp q) :
    coefficient e a (rename (outIdx e) (W q ^ L) * determinant R (degreeInput e p d)) =
      ∑ u ∈ compositions d, amplitude p u • layoutPhase e •
        ∑ S : BlockRows (N+1) (r+1), orientation S.val •
          coeff a (detOn (adjusted L d ∘ R ∘ outside e S) (outWord q (r+1) p u)) •
            detOn (R ∘ inside S) (inWord r p u) := by
  rw [← mixedDet_clears e h, degreeInput_expansion _ hp]
  simp only [map_sum, map_smul, mixedDet_split]

end FQHEResearch.JainA05RankStability.Exterior
