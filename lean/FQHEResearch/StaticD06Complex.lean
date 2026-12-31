import FQHEResearch.StaticD06Pair

/-! Complex lifts for real Gram matrices. The real and imaginary parts
minimize independently, including when the prescribed amplitude is zero. -/

namespace FQHEResearch.StaticD06
open StaticD03
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {q : V → ℝ} {read : V → ℝ}

/-- Real coordinate pairs of a complex vector in the same basis. -/
def fiber (read : V → ℝ) (z : ℂ) : Set (V × V) :=
  {v | read v.1 = z.re ∧ read v.2 = z.im}

def extend (q : V → ℝ) (x : V × V) := q x.1 + q x.2

theorem real_bound (hq : Form q) (hr : ∀ (a : ℝ) x, read (a • x) = a * read x)
    (x : V) : (read x)^2 * minimum q {y | read y = 1} ≤ q x := by
  by_cases h : read x = 0
  · simpa [h] using hq.nonneg x
  have hx : (read x)⁻¹ • x ∈ {y | read y = 1} := by
    change read _ = 1
    rw [hr, inv_mul_cancel₀ h]
  have hm := minimum_le (fun y _ => hq.nonneg y) hx
  rw [hq.scale, inv_pow, inv_mul_eq_div] at hm
  exact (le_div_iff₀' (sq_pos_of_ne_zero h)).mp hm

theorem complex_lift (hq : Form q) (hr : ∀ (a : ℝ) x, read (a • x) = a * read x)
    (hm : ∃ y ∈ {y | read y = 1}, minimum q {y | read y = 1} = q y) (z : ℂ) :
    ∃ y ∈ fiber read z, extend q y = ‖z‖^2 * minimum q {y | read y = 1} ∧
      ∀ x ∈ fiber read z, extend q y ≤ extend q x := by
  obtain ⟨v,hv,he⟩ := hm
  change read v = 1 at hv
  have hn : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  refine ⟨(z.re • v,z.im • v), ?_, ?_, ?_⟩
  · simp [fiber,hr,hv]
  · rw [extend, hn, he, add_mul, hq.scale, hq.scale]
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change read x = z.re at hx
    change read y = z.im at hy
    change q (z.re • v) + q (z.im • v) ≤ q x + q y
    rw [hq.scale,hq.scale,← hx,← hy,← he]
    exact add_le_add (real_bound hq hr x) (real_bound hq hr y)

theorem scaled_minimum (hq : Form q) (hr : ∀ (a : ℝ) x, read (a • x) = a * read x)
    (hm : ∃ y ∈ {y | read y = 1}, minimum q {y | read y = 1} = q y)
    (z : ℂ) {c : ℝ} (hc : 0 ≤ c) :
    minimum (fun x => c * extend q x) (fiber read z) =
      c * (‖z‖^2 * minimum q {y | read y = 1}) := by
  obtain ⟨y,hy,he,hl⟩ := complex_lift hq hr hm z
  rw [minimum_eq hy (fun x hx => mul_le_mul_of_nonneg_left (hl x hx) hc),he]

end
end FQHEResearch.StaticD06
