import FQHEResearch.StaticD03Min

/-! Stability of the variational lower bound on a fixed positive block.
Only the local limit must be definite. -/

namespace FQHEResearch.StaticD03
open Filter Topology Metric Set
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T : Type*} [TopologicalSpace T] {Q : T → V → ℝ} {t : T} {u : ℕ → T}

/-- One scalar comparison holds simultaneously for all lifts, including
arbitrarily large amplitudes in the excited levels. -/
theorem eventual_comparison (hc : ∀ x, ContinuousAt (Function.uncurry Q) (t,x))
    (hs : ∀ r (a : ℝ) x, Q r (a • x) = a ^ 2 * Q r x) (hp : Strict (Q t))
    (hu : Tendsto u atTop (𝓝 t)) {c : ℝ} (h : c < 1) :
    ∀ᶠ n in atTop, ∀ x, c * Q t x ≤ Q (u n) x := by
  haveI : ProperSpace V := FiniteDimensional.proper ℝ V
  let U := {z : T × V | c * Q t z.2 < Q z.1 z.2}
  have hsub : ({t} : Set T) ×ˢ sphere (0 : V) 1 ⊆ interior U := by
    rintro ⟨r,x⟩ ⟨hr, hx⟩
    change r = t at hr
    subst r
    have hx' : x ≠ 0 := by intro he; simp [he, mem_sphere] at hx
    rw [mem_interior_iff_mem_nhds]
    have hmap : Tendsto (fun z : T × V => (t, z.2)) (𝓝 (t,x)) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
    have hq : ContinuousAt (fun z : T × V => c * Q t z.2) (t, x) :=
      tendsto_const_nhds.mul ((hc x).tendsto.comp hmap)
    exact hq.eventually_lt (hc x) (mul_lt_of_lt_one_left (hp x hx') h)
  obtain ⟨s, v, hso, _, ht, hv, he⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior hsub
  filter_upwards [hu (hso.mem_nhds (ht (mem_singleton t)))] with n hn x
  by_cases hx : x = 0
  · have hz (r : T) : Q r 0 = 0 := by simpa using hs r 0 0
    simp [hx, hz]
  have hx' : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
    simp [mem_sphere, norm_smul, norm_ne_zero_iff.mpr hx]
  have hcomp : c * Q t (‖x‖⁻¹ • x) < Q (u n) (‖x‖⁻¹ • x) :=
    show (u n, ‖x‖⁻¹ • x) ∈ U from
      interior_subset (he (show (u n, ‖x‖⁻¹ • x) ∈ s ×ˢ v from ⟨hn, hv hx'⟩))
  rw [hs, hs, mul_left_comm] at hcomp
  exact le_of_lt (lt_of_mul_lt_mul_left hcomp (sq_nonneg _))

private theorem scale_below {m b : ℝ} (hm : 0 ≤ m) (hb : b < m) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ b < c * m := by
  rcases hm.eq_or_lt with h | h
  · exact ⟨0, le_rfl, one_pos, by simpa [← h] using hb⟩
  obtain ⟨c, hc, hc'⟩ := exists_between
    (max_lt (show (0 : ℝ) < 1 by exact one_pos)
      (show b / m < 1 by simpa using (div_lt_iff₀ h).mpr (by simpa)))
  exact ⟨c, (lt_of_le_of_lt (le_max_left _ _) hc).le, hc',
    (div_lt_iff₀ h).mp (lt_of_le_of_lt (le_max_right _ _) hc)⟩

/-- A lower bound valid for every vector in the local constraint set. -/
theorem lower_stable (hc : ∀ x, ContinuousAt (Function.uncurry Q) (t,x))
    (hs : ∀ r (a : ℝ) x, Q r (a • x) = a ^ 2 * Q r x)
    (hq : Form (Q t)) (hp : Strict (Q t)) (hu : Tendsto u atTop (𝓝 t))
    {S : Set V} (hne : S.Nonempty) {b : ℝ} (hb : b < minimum (Q t) S) :
    ∃ d > b, ∀ᶠ n in atTop, ∀ x ∈ S, d ≤ Q (u n) x := by
  obtain ⟨c, hc0, hc1, hbc⟩ := scale_below (le_minimum hne fun x _ => hq.nonneg x) hb
  refine ⟨_, hbc, ?_⟩
  filter_upwards [eventual_comparison hc hs hp hu hc1] with n hn x hx
  exact le_trans (mul_le_mul_of_nonneg_left (minimum_le (fun y _ => hq.nonneg y) hx) hc0) (hn x)

end
end FQHEResearch.StaticD03