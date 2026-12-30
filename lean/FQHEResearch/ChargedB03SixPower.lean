import FQHEResearch.ChargedB03SixLabels

/-! Multiplication by a single Vandermonde on the four coefficients.
The antidiagonal collapses by the prefix bounds, with no expansion
of the 720-term determinant. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainSixDirectionPolynomials

variable {m a b : ℕ} {F : P 5}

noncomputable def part (m a b : ℕ) (t : Fin (a+1) × Fin (b+1)) : Exp × Exp :=
  (step t.1 t.2, lab m (a-t.1) (b-t.2))

theorem part_injective : Function.Injective (part m a b) := by
  intro u v he
  have h1 := DFunLike.congr_fun (congrArg Prod.fst he) 2
  have h2 := DFunLike.congr_fun (congrArg Prod.fst he) 4
  simp [part,step,exp6_apply] at h1 h2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem part_add (ha : a ≤ 1) (hb : b ≤ 1) (t : Fin (a+1) × Fin (b+1)) :
    (part m a b t).1 + (part m a b t).2 = lab (m+1) a b := by
  have := t.1.isLt
  have := t.2.isLt
  ext i
  fin_cases i <;> simp [part,step,lab,exp6_apply] <;> omega

theorem part_complete (ha : a ≤ 1) (hb : b ≤ 1) {d e : Exp}
    (hd : Bounds 1 0 d) (he : Bounds m 1 e)
    (hs : d+e = lab (m+1) a b) : ∃ t, part m a b t = (d,e) := by
  have h (i) := DFunLike.congr_fun hs i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp [lab,exp6_apply] at h0 h1 h2 h3 h4 h5
  unfold Bounds at hd he
  let t : Fin (a+1) × Fin (b+1) := (⟨d 2-2,by omega⟩,⟨d 4-4,by omega⟩)
  have ht : (part m a b t).1 = d := by
    ext i
    fin_cases i <;> simp [part,t,step,exp6_apply] <;> omega
  refine ⟨t,Prod.ext ht ?_⟩
  have heq := part_add (m:=m) ha hb t
  rw [ht,← hs] at heq
  exact add_left_cancel heq

theorem coeff_next (hf : Ordered m 1 F) (ha : a ≤ 1) (hb : b ≤ 1) :
    coeff (lab (m+1) a b) (Delta 5 * F) =
      ∑ t : Fin (a+1) × Fin (b+1), (-1:ℂ)^t.1.val * (-1:ℂ)^t.2.val *
        coeff (lab m (a-t.1) (b-t.2)) F := by
  classical
  let S := Finset.univ.image (part m a b)
  have hs : S ⊆ Finset.antidiagonal (lab (m+1) a b) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_antidiagonal.mpr (part_add ha hb t)
  rw [coeff_mul,← Finset.sum_subset hs]
  · unfold S
    rw [Finset.sum_image part_injective.injOn]
    apply Finset.sum_congr rfl
    intro t _
    have := t.1.isLt
    have := t.2.isLt
    exact congrArg (· * coeff (lab m (a-t.1) (b-t.2)) F)
      (step_coeff (a:=t.1) (b:=t.2) (by omega) (by omega))
  · rintro ⟨d,e⟩ hde hn
    by_contra hne
    have hd := delta_ordered d (left_ne_zero_of_mul hne)
    have he := hf e (right_ne_zero_of_mul hne)
    obtain ⟨t,ht⟩ := part_complete ha hb hd he (Finset.mem_antidiagonal.mp hde)
    exact hn (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,ht⟩)

end FQHEResearch.SingleHole.Six
