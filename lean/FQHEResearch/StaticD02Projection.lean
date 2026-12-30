import FQHEResearch.StaticD02Input

/-! Reading off the LLL amplitudes intertwines D.3 and the B.3 sphere projection. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open JainSphereChart JainSphereProjectionActual MeasureTheory

theorem project_overlap (T : Exterior m (q+1)) :
    overlap p _ _ (projected p m q T) = overlap p _ _ (parent p m q T) :=
  ((fixed_LLL (parent p m q T) (projected p m q T)).mp rfl).symm

theorem overlap_integrated (p : ℕ) (T : Exterior m (q+1))
    (G : (Fin (q+1) → ℝ) → (Fin (q+1) → ℝ) → ℂ)
    (hG : ∀ s, wave _ _ (table _ _ _ (parent p m q T)) s = G (radius s) (phase s))
    (r : Fin (q+1) → Fin (p*q+m+1)) :
    overlap p _ _ (projected p m q T) r =
      chargedB01TensorIntegral (q+1) (fun z φ =>
        star (∏ i, hol (p*q+m-(r i).val) (r i).val (z i) (φ i)) *
          G z φ) := by
  rw [project_overlap, overlap_integral]
  let F := fun (z φ : Fin (q+1) → ℝ) => star (∏ i, hol (p*q+m-(r i).val) (r i).val (z i) (φ i)) *
    G z φ
  let y := parent p m q T
  have he (s : Sample (q+1)) : F (radius s) (phase s) =
      star (lowMode (p*q+m) r s) * wave _ _ (table _ _ _ y) s := by
    unfold y
    rw [low_apply, hG]
  have hc : Continuous (fun s : Sample (q+1) => F (radius s) (phase s)) := by
    simp_rw [he]
    exact (lowMode _ r).continuous.star.mul (wave _ _ _).continuous
  have h := tensor_integral (q+1) F hc
  simp_rw [he] at h
  exact h

def read (p m q : ℕ) (x : lowest p (q+1) (p*q+m)) : Poly (q+1) :=
  ∑ r : Fin (q+1) → Fin (p*q+m+1),
    MvPolynomial.monomial (chargedExponentVector (fun i => (r i).val))
      (overlap p _ _ x r / ∏ i, chartInner
        (hol (p*q+m-(r i).val) (r i).val) (hol (p*q+m-(r i).val) (r i).val))

theorem actual_projection (p m q : ℕ) (x : chargedLiteralExterior m (q+1)) :
    read p m q (projected p m q (basisChange p m q x)) =
      chargedPowerActualProjection p m q x := by
  unfold read chargedPowerActualProjection
  apply Finset.sum_congr rfl
  intro j _
  rw [overlap_integrated p _ (input p m q x) (parent_apply p x)]
  rfl

end
end FQHEResearch.StaticD02
