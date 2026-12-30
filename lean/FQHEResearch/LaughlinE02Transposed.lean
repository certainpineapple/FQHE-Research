import FQHEResearch.LaughlinE02Coordinates
import FQHEResearch.LaughlinE02Response

/-! The transformed south columns select precisely the conjugate
Schur labels. The sign in (11) is (-1)^d. -/

open Matrix Equiv MvPolynomial
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A B : ℕ} {d : ℤ}

def transposeLabel (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B) :
    Label a A d → Label b B d :=
  conjugate (show A ≤ N by omega) hB (layout_size e)

theorem transposeLabel_injective (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B) :
    Function.Injective (transposeLabel (d := d) e hA hB) :=
  conjugate_injective _ _ _

def schurMinor (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B) (d : ℤ) :=
  (-1 : ℂ)^d.toNat • (coordinates e A B d).submatrix id (transposeLabel e hA hB)

theorem south_response (hB : N ≤ B) (p : Label a A d) (z : Label b B d)
    (hn : N = a+b) :
    ((schurWindow b B d)ᵀ * southMatrix N a A b B d) z p = mult b * response N p z := by
  rw [mul_apply]
  by_cases h : 0 < N
  · exact test_schur p z (dual N A) (fun k hk => if_neg (by omega))
  · have hb : b = 0 := by omega
    have he (y : Exp b) : probeCoeff p (fun _ => 0) y = southTest N p y := by
      unfold probeCoeff southTest
      haveI : IsEmpty (Fin b) := by rw [hb]; infer_instance
      simp
    have hf : minor (fun _ => 0) z = minor (dual N A) z := by
      haveI : IsEmpty (Fin b) := by rw [hb]; infer_instance
      simp [minor]
    have hh := test_schur p z (fun _ => 0) (fun _ _ => rfl)
    simp_rw [he, hf] at hh
    exact hh

theorem selected_columns (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B) (d : ℤ) :
    coordinates e A B d * ((schurWindow b B d)ᵀ * southMatrix N a A b B d) =
      (mult b * parity (Fin.revPerm (n := N))) •
        (schurMinor e hA hB d * (transition a A d)ᵀ) := by
  classical
  let f := transposeLabel (d := d) e hA hB
  ext p q
  rw [mul_apply, smul_apply, smul_eq_mul, mul_apply, Finset.mul_sum]
  simp_rw [fun z => south_response hB q z (layout_size e)]
  let g (z : Label b B d) := coordinates e A B d p z * (mult b * response N q z)
  have hs : ∑ z, g z = ∑ t, g (f t) := by
    rw [← Finset.sum_image (transposeLabel_injective e hA hB).injOn]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have he : response N q z = 0 := by
      by_contra h
      obtain ⟨t,ht⟩ := response_support (layout_size e) hA hB q z h
      exact hz (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)
    dsimp only [g]
    rw [he, mul_zero, mul_zero]
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro t _
  dsimp only [g, f, transposeLabel]
  rw [response_conjugate (layout_size e) hA hB, schurMinor, smul_apply, smul_eq_mul,
    submatrix_apply, transpose_apply, id_eq, twist, transposeLabel]
  ring

end FQHEResearch.Laughlin.Boson
