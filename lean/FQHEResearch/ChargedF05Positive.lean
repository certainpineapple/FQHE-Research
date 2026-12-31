import FQHEResearch.ChargedF05Mass

/-! Positivity of the ordered chamber functional. -/

open Function MeasureTheory MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows

variable {n p : ℕ}

def realPos (z : ℂ) := ∃ r : ℝ, 0 < r ∧ z = (r : ℂ)

theorem realPos.mul {z w : ℂ} (hz : realPos z) (hw : realPos w) : realPos (z*w) := by
  obtain ⟨a,ha,rfl⟩ := hz
  obtain ⟨b,hb,rfl⟩ := hw
  exact ⟨a*b,mul_pos ha hb,(Complex.ofReal_mul _ _).symm⟩

theorem realPos.pow {z : ℂ} (hz : realPos z) (k : ℕ) : realPos (z^k) := by
  obtain ⟨a,ha,rfl⟩ := hz
  exact ⟨a^k,pow_pos ha k,(Complex.ofReal_pow _ _).symm⟩

theorem realPos.prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, realPos (f i)) : realPos (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (by simp)).mul (ih (fun j hj => hf _ (by simp [hj])))

theorem realPos.cancel {z w : ℂ} (hz : realPos z) (hw : realPos (z*w)) : realPos w := by
  obtain ⟨a,ha,rfl⟩ := hz
  obtain ⟨b,hb,he⟩ := hw
  refine ⟨b/a,div_pos hb ha,?_⟩
  rw [Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr ha.ne'),mul_comm,he]

theorem mass_pos (hp : 2 ≤ p) (F : P n)
    (hF : ∀ x ∈ chamber (n+1), realPos (value x F)) : mass n hp F ≠ 0 := by
  let f := fun x => density p x * value x F
  have hi : IntegrableOn f (chamber (n+1)) :=
    chamber_integrable ((continuous_density hp).mul (continuous_value F))
  have hf (x : Fin (n+1) → ℝ) (hx : x ∈ chamber (n+1)) : 0 < (f x).re := by
    have hd : realPos (density p x) := realPos.prod _ _ (fun i _ => ⟨rho p (x i),
      Real.rpow_pos_of_pos (mul_pos (hx.1 i).1 (sub_pos.mpr (hx.1 i).2)) _,rfl⟩)
    obtain ⟨a,ha,he⟩ := hd.mul (hF x hx)
    simp only [f,he,Complex.ofReal_re,ha]
  have hnn : 0 ≤ᵐ[volume.restrict (chamber (n+1))] (fun x => (f x).re) :=
    (ae_restrict_mem (chamber_open _).measurableSet).mono (fun x hx => (hf x hx).le)
  have hpos : 0 < ∫ x in chamber (n+1), (f x).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (Integrable.re hi)]
    exact lt_of_lt_of_le ((chamber_open _).measure_pos volume (chamber_nonempty _))
      (measure_mono fun x hx => ⟨(hf x hx).ne',hx⟩)
  have he : (∫ x in chamber (n+1), (f x).re) = (mass n hp F).re := integral_re hi
  intro hz
  rw [he,hz,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

end FQHEResearch.OrbitalWindow
