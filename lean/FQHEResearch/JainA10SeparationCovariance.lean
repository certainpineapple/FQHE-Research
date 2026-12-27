import FQHEResearch.JainA10SeparationChart

/-! Paper I, (A.10). Separate the moving roots from the measurement
point by composing rotations and comparing polynomial coefficients. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {q d r F : ℕ} {t s : ℂ} {w : Fin (q+1) → ℂ}

theorem chart_den {x : ℂ} (hx : 1+t*x ≠ 0) (s : ℂ) :
    1+(t+s)*x = (1+t*x)*(1+s*chart t x) := by
  unfold chart
  field_simp
  ring

theorem chart_add (ht : t ∈ admissible w) (hs : s ∈ admissible (chart t ∘ w)) :
    t+s ∈ admissible w ∧ chart (t+s) ∘ w = chart s ∘ (chart t ∘ w) ∧
    weight F (t+s) w = weight F t w * weight F s (chart t ∘ w) := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [chart_den (ht i)]
    exact mul_ne_zero (ht i) (hs i)
  · funext i
    simp only [Function.comp_apply, chart, chart_den (ht i), div_mul_eq_div_div]
  · rw [weight, weight, weight, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [chart_den (ht i), mul_pow]; rfl

theorem eval_chart_nodes (r : ℕ) (ht : t ∈ admissible w) {x : ℂ} (hx : 1+t*x ≠ 0) :
    (1+t*x)^((q+1)*r) * weight r t w * (nodes (chart t ∘ w) r).eval (chart t x) =
      (nodes w r).eval x := by
  have he : (1+t*x)^((q+1)*r) = ∏ _ : Fin (q+1), (1+t*x)^r := by
    simp [← pow_mul, Nat.mul_comm]
  rw [he, weight, nodes, nodes, eval_prod, eval_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eval_pow, eval_sub, eval_X, eval_C, Function.comp_apply, chart_diff hx (ht i)]
  rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ (mul_ne_zero hx (ht i))]

theorem turn_nodes (hd : (q+1)*r ≤ d) (ht : t ∈ admissible w) :
    weight r t w • turn d t (nodes (chart t ∘ w) r) =
      nodes w r * (1+C t*X)^(d-(q+1)*r) := by
  apply eq_of_infinite_eval_eq
  refine (infinite_affine t).mono ?_
  intro x hx
  change 1+t*x ≠ 0 at hx
  rw [Set.mem_setOf_eq, smul_eq_C_mul, eval_mul, eval_C, eval_turn hx
    ((degree_nodes _ _).trans hd), eval_mul, eval_pow, eval_add, eval_one, eval_mul, eval_C,
    eval_X, ← eval_chart_nodes r ht hx]
  conv => lhs; rhs; lhs; rw [← Nat.add_sub_of_le hd, pow_add]
  ring

/-- Equation (A.8) at all nonsingular points, used here as a
polynomial identity. The actual lowering lift is constructed below. -/
def OnPowers (F d : ℕ) (L : (Fin (q+1) → ℂ) → ℂ[X] →ₗ[ℂ] ℂ)
    (u : (Fin (q+1) → ℂ) → ℂ) : Prop :=
  ∀ w, ∀ t ∈ admissible w, L w ((1+C t*X)^d) = weight F t w * u (chart t ∘ w)

variable {L : (Fin (q+1) → ℂ) → ℂ[X] →ₗ[ℂ] ℂ} {u : (Fin (q+1) → ℂ) → ℂ}

theorem covariance (h : OnPowers F d L u) (ht : t ∈ admissible w)
    {g : ℂ[X]} (hg : g.natDegree ≤ d) :
    L w (turn d t g) = weight F t w * L (chart t ∘ w) g := by
  refine by_powers ((L w).comp (turn d t)) (weight F t w • L (chart t ∘ w))
    (infinite_admissible (chart t ∘ w)) ?_ g hg
  intro s hs
  obtain ⟨ha,hc,hw⟩ := chart_add (F:=F) ht hs
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, turn_power,
    h w _ ha, h _ _ hs, hc, hw, mul_assoc]

theorem separated_inputs (h : OnPowers F d L u) (hd : (q+1)*r ≤ d)
    (hz : ∀ z, Function.Injective z → (∀ i, z i ≠ 0) → L z (nodes z r) = 0)
    (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0)
    (p : ℂ[X]) (hp : p.natDegree ≤ d-(q+1)*r) : L w (nodes w r * p) = 0 := by
  refine by_powers ((L w).comp (LinearMap.mul ℂ ℂ[X] (nodes w r))) 0
    (infinite_admissible w) ?_ p hp
  intro t ht
  change L w (nodes w r * (1+C t*X)^(d-(q+1)*r)) = 0
  rw [← turn_nodes hd ht, map_smul, covariance h ht ((degree_nodes _ _).trans hd),
    hz _ (chart_injective ht hw) (fun i => div_ne_zero (hn i) (ht i)), mul_zero, smul_zero]

end
end FQHEResearch.JainA10Separation
