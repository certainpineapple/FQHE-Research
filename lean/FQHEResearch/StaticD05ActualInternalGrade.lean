import FQHEResearch.StaticD05ActualInternalContact
import FQHEResearch.PairedH03Grading

/-! Homogeneity of actual centre-chart readout and its local rows.
All row input polynomials have fixed degree when the fixed cluster
lift does; distinct packets therefore share the same low degree. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
noncomputable section

variable {s : ℕ}

theorem orth_rotate_grade (A : Fin s → Axis s) {d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (orthRotate A f).IsHomogeneous d := by
  rw [← support_sum_monomial_coeff f,map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have h := PairedH03.homogeneous_eval (g:=fun i => linear (A i))
    (w:=fun _ => 1) (fun i => linear_grade (A i)) m (coeff m f)
  have hd := grade_sum hf (mem_support_iff.mp hm)
  change (orthRotate A (monomial m (coeff m f))).IsHomogeneous
    (PairedH03.mass (fun _ : Fin s => 1) m) at h
  simpa only [PairedH03.mass,mul_one,hd] using h

end
end FQHEResearch.StaticD04

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem pair_center_read_grade (i j : Fin s) {d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (pairCenterRead i j f).IsHomogeneous d := by
  unfold pairCenterRead
  rw [zero_slot_eq_window]
  exact slot_window_homogeneous (orth_rotate_grade _ hf)

theorem pair_diff_grade (i j : Fin s) {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (pairDiff i j f).IsHomogeneous (d-1) :=
  (derivative_grade hf j).sub (derivative_grade hf i)

theorem pair_derive_grade {p : ℕ} (hp : p=1 ∨ p=2) (i j : Fin s)
    {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (pairJetDerive p i j f).IsHomogeneous (d-(p-1)) := by
  rcases hp with rfl|rfl
  · exact hf
  · exact pair_diff_grade i j hf

end
end FQHEResearch.StaticD05
