import FQHEResearch.JainA05DetectorCount

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalRows JainA05RowSweep JainA05RowProducts JainA02OperatorDeterminant

variable {q p : ℕ}

theorem position_read (w : Fin (q+1) → ℂ) (σ : Choices q) (p : ℕ)
    (h : P q →ₗ[ℂ] P q) (A : P (ambient q) →ₗ[ℂ] P (ambient q))
    (ha : ActsOn (split q) h A) (F : P (ambient q)) (H : P q)
    (hh : ∀ d : Exp q, coeff (powers p d (q+1) σ)
      (shift (positions (q:=q) 0 (q+1) w) F) = coeff d H) :
    coeff (exponent p σ) (shift (centers w) (A F)) =
      coeff (restrictExp (inIdx (split q)) (exponent p σ)) (shift w (h H)) := by
  have he : centers w ∘ inIdx (split q) = w := by
    funext i
    rw [Function.comp_apply,(inside i).1,← (inside i).2,centers_slot]
  have ht : positions (q:=q) 0 (q+1) w ∘ inIdx (split q) = 0 := by
    funext i
    rw [Function.comp_apply,(inside i).1]
    exact (activeSlot_read p 0 0 σ w i).1
  have hz : centers w ∘ outIdx (split q) =
      positions (q:=q) 0 (q+1) w ∘ outIdx (split q) := by
    funext j
    obtain ⟨i,b,h₁,h₂⟩ := outside j
    rw [Function.comp_apply,Function.comp_apply,h₁,← h₂,centers_slot,h₂]
    exact (pairSlot_read (q:=q) p 0 0 σ w i b).1.symm
  suffices coeff (exponent p σ) (shift (centers w) (A F)) =
      coeff (restrictExp (inIdx (split q)) (exponent p σ))
        (shift (centers w ∘ inIdx (split q)) (h H)) by rwa [he] at this
  refine ha.read _ _ ht hz _ (fun d => powers p d (q+1) σ) ?_ ?_ F H hh
  · intro d
    ext j
    obtain ⟨i,b,h₁,h₂⟩ := outside j
    change powers p d (q+1) σ (outIdx (split q) j) = exponent p σ (outIdx (split q) j)
    rw [h₁,← h₂,exponent_slot,h₂]
    exact (pairSlot_read p d 0 σ w i b).2
  · intro d
    ext i
    change powers p d (q+1) σ (inIdx (split q) i) = d i
    rw [(inside i).1]
    exact (activeSlot_read p d 0 σ w i).2

/-- Exact trimer detector after an arbitrary operator on active slots.
Both valid endpoint orders add. At p=1 all six permutations survive. -/
theorem measurement (hp : 1 ≤ p) (w : Fin (q+1) → ℂ)
    (r : Fin (q+1) → Polynomial ℂ) (R : Fin (q+1) → Row)
    (hr : ∀ i j, i ≠ j → factor (w i) (p+1) ∣ r j)
    (hR : ∀ i j, High p (w i) (R j))
    (h : P q →ₗ[ℂ] P q) (A : P (ambient q) →ₗ[ℂ] P (ambient q))
    (ha : ActsOn (split q) h A) :
    detector p w (A (localDet p (pairs p R (q+1) w r))) =
      (count p)^(q+1) * amplitude p (q+1) w r 1 *
        eval w (h (det (J q p (G p w)) R)) := by
  rw [detector_apply,← weight_sum,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  let b := (∏ i, edge p (σ i)) * amplitude p (q+1) w r 1
  have hh (d : Exp q) :
      coeff (powers p d (q+1) σ)
        (shift (positions (q:=q) 0 (q+1) w) (localDet p (pairs p R (q+1) w r))) =
      coeff d (b • det (J q p (G p w)) R) := by
    rw [coeff_smul,smul_eq_mul]
    simpa only [b,J_one,det_apply,one_mul,shift_zero] using chain hp w r R hr hR 1 0 d σ
  rw [position_read w σ p h A ha _ _ hh,map_smul,map_smul,coeff_smul,smul_eq_mul]
  by_cases hσ : (∏ i, edge p (σ i)) = 0
  · simp [b,hσ]
  · rw [no_active p σ hσ,eval_shift]
    unfold b
    ring

end FQHEResearch.JainA05Detector
