import FQHEResearch.JainA07Readout

/-! Affine chart of the normalized sphere measure. The single
excluded pole has zero area. Its treatment does not change the
operator represented by a contact integral. -/

open MeasureTheory
open scoped Real ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA06

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  have h : phase t = Complex.exp (((2*π*t:ℝ):ℂ)*Complex.I) := by
    unfold phase
    push_cast
    congr 1
    ring
  rw [h,Complex.norm_exp_ofReal_mul_I]

theorem chart_weight {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    1 + ‖coord x t‖^2 = (1-x)⁻¹ := by
  rw [coord,norm_div,norm_mul,phase_norm,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt hx,Real.sq_sqrt (sub_pos.mpr ht).le]
  have h := (sub_pos.mpr ht).ne'
  field_simp

theorem sphere_congr {F G : ℝ → ℝ → ℂ}
    (h : ∀ x, 0 ≤ x → x < 1 → ∀ t, F x t = G x t) : sphere F = sphere G := by
  have hh : ∀ᵐ x : ℝ, x ≠ 1 := by simp [ae_iff]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hh] with x hx
  rw [Set.uIoc_of_le zero_le_one]
  intro h₀
  exact congrArg (fun f : ℝ → ℂ => ∫ t in (0:ℝ)..1, f t)
    (funext (h x h₀.1.le (lt_of_le_of_ne h₀.2 hx)))

variable {k M : ℕ} (q : Direction k M) (A : P k → Polynomial ℂ)

noncomputable def affineValue (f : H k M) (w : ℂ) :=
  (A (polynomial f).val).eval w / (Real.sqrt (1+‖w‖^2):ℂ)^spin2 q

noncomputable def affinePair (f g : H k M) (w : ℂ) :=
  (((spin2 q:ℂ)+1) / Z q) * (conj (affineValue q A f w) * affineValue q A g w)

variable {q A} {V : Submodule ℂ (H k M)}

theorem Readout.value (h : Readout q A V) {f : H k M} (hf : f ∈ V)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    affineValue q A f (coord x t) = coherent q f x t := by
  rw [affineValue,h.affine hf ht,chart_weight hx ht,Real.sqrt_inv,Complex.ofReal_inv,
    inv_pow,div_inv_eq_mul,mul_comm]

theorem Readout.pair (h : Readout q A V) {f g : H k M} (hf : f ∈ V) (hg : g ∈ V)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    affinePair q A f g (coord x t) = localPair q f g x t := by
  rw [affinePair,localPair,h.value hf hx ht,h.value hg hx ht]

theorem Readout.integral (h : Readout q A V) {f g : H k M} (hf : f ∈ V) (hg : g ∈ V) :
    sphere (fun x t => affinePair q A f g (coord x t)) = @inner ℂ _ _ f (pick q g) := by
  rw [← local_resolution]
  exact sphere_congr fun _ hx ht => h.pair hf hg hx ht

end FQHEResearch.JainA07