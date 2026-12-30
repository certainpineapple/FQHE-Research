import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Constrained energy in a fixed block. The lift has no norm constraint. -/

namespace FQHEResearch.StaticD03
open Set Metric
noncomputable section

variable {V : Type*}

/-- Eq. (D.3), expressed directly in terms of the feasible amplitudes. -/
def minimum (q : V → ℝ) (S : Set V) : ℝ := sInf (q '' S)

theorem minimum_eq {q : V → ℝ} {S : Set V} {x : V} (hx : x ∈ S)
    (h : ∀ y ∈ S, q x ≤ q y) : minimum q S = q x :=
  IsLeast.csInf_eq (s := q '' S) ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩

theorem le_minimum {q : V → ℝ} {S : Set V} (hne : S.Nonempty)
    {b : ℝ} (h : ∀ y ∈ S, b ≤ q y) : b ≤ minimum q S :=
  le_csInf (hne.image q) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem minimum_le {q : V → ℝ} {S : Set V} (h : ∀ y ∈ S, 0 ≤ q y)
    {x : V} (hx : x ∈ S) : minimum q S ≤ q x :=
  csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact h y hy⟩ ⟨x, hx, rfl⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Form (q : V → ℝ) : Prop where
  cont : Continuous q
  scale : ∀ (r : ℝ) (x : V), q (r • x) = r ^ 2 * q x
  nonneg : ∀ x, 0 ≤ q x

theorem Form.zero {q : V → ℝ} (h : Form q) : q 0 = 0 := by
  simpa using h.scale 0 0

def Strict (q : V → ℝ) := ∀ x : V, x ≠ 0 → 0 < q x

variable [FiniteDimensional ℝ V]

/-- Coercivity is needed only in the limiting local block. -/
theorem coercive {q : V → ℝ} (h : Form q) (hp : Strict q) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖ ^ 2 ≤ q x := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  rcases subsingleton_or_nontrivial V with hv | hv
  · exact ⟨1, one_pos, fun x => by rw [Subsingleton.elim x 0, h.zero]; simp⟩
  obtain ⟨v, hv'⟩ := exists_norm_eq V (show (0:ℝ) ≤ 1 by norm_num)
  obtain ⟨u, hu, hm⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
    ⟨v, by simpa [mem_sphere] using hv'⟩ h.cont.continuousOn
  refine ⟨q u, hp u (by intro he; simp [he, mem_sphere] at hu), fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.zero]
  have hu' : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    simp [mem_sphere, norm_smul, norm_ne_zero_iff.mpr hx]
  have hs : q u ≤ q (‖x‖⁻¹ • x) := hm hu'
  rw [h.scale, inv_pow, inv_mul_eq_div] at hs
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp hs

theorem attained {q : V → ℝ} (h : Form q) (hp : Strict q) {S : Set V}
    (hs : IsClosed S) (hne : S.Nonempty) : ∃ x ∈ S, minimum q S = q x := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨c, hc, hbound⟩ := coercive h hp
  obtain ⟨x, hx⟩ := hne
  let R := q x / c + 1
  have hb (y : V) (hy : q y ≤ q x) : y ∈ closedBall (0 : V) R := by
    rw [mem_closedBall, dist_zero_right]
    have ht : ‖y‖ ^ 2 ≤ q x / c :=
      (le_div_iff₀' hc).mpr ((hbound y).trans hy)
    unfold R
    nlinarith [sq_nonneg (‖y‖ - 1)]
  obtain ⟨y, hy, hm⟩ := ((isCompact_closedBall 0 R).inter_right hs).exists_isMinOn
    ⟨x, hb x le_rfl, hx⟩ h.cont.continuousOn
  refine ⟨y, hy.2, minimum_eq hy.2 fun z hz => ?_⟩
  rcases le_total (q z) (q x) with hzx | hxz
  · exact hm ⟨hb z hzx, hz⟩
  · exact le_trans (hm ⟨hb x le_rfl, hx⟩) hxz

end
end FQHEResearch.StaticD03