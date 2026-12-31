import FQHEResearch.ChargedF05FreeBuild

/-! Realization of every symmetric regular family multiplied by the
wall. The averaging here acts solely on the free variables. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n k j p : ℕ}

theorem family_avg (hp : 2 ≤ p) {T : Chart k j → V n} (hr : Family (coeffs k j) T)
    {a : Chart k j → ℂ} (ha : a ∈ coeffs k j) :
    Free p (fun q => a q • average (T q)) := by
  induction hr generalizing a with
  | const F => exact free_coeff hp ha _ (avg_sym _)
  | add _ _ h g =>
    simp only [average,map_add,Finset.sum_add_distrib,smul_add]
    exact (h ha).add (g ha)
  | scale hb _ h =>
    simpa only [average,map_smul,← Finset.smul_sum,Pi.mul_apply,mul_smul] using
      h ((coeffs _ _).mul_mem ha hb)

theorem regular (hp : 2 ≤ p) (k : ℕ) : FreeBuild p k := by
  intro n j T hr hs
  have h := family_avg hp hr (show (1 : Chart k j → ℂ) ∈ coeffs k j from (coeffs _ _).one_mem)
  have he (q : Chart k j) : average (T q) = (Fintype.card (Perm (Fin n)) : ℂ) • T q := by
    have h := hs q
    unfold Sym at h
    simp only [average,h,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change Free p T
  simpa only [Pi.one_apply,one_smul,he,inv_smul_smul₀ hc] using
    h.scale (Fintype.card (Perm (Fin n)) : ℂ)⁻¹

end FQHEResearch.OrbitalWindow.Mark
