import FQHEResearch.StaticD03Stability

/-! Discard positive contact channels for the lower bound and put back
a single test lift for the upper bound. The remaining orbitals can depend
on the flux, with arbitrarily small nonzero eigenvalues. -/

namespace FQHEResearch.StaticD03
open Filter Topology Set
noncomputable section

variable {V : Type*} {W : ℕ → Type*}

/-- All unconstrained amplitudes outside the polar sector are parameterized by W.
The residual includes contact channels that couple the two sectors. -/
def full (q : ℕ → V → ℝ) (r : ∀ n, V → W n → ℝ) (S : Set V) (n : ℕ) : ℝ :=
  minimum (fun z : V × W n => q n z.1 + r n z.1 z.2) (S ×ˢ univ)

theorem full_tendsto {q : ℕ → V → ℝ} {r : ∀ n, V → W n → ℝ} {S : Set V}
    {x : V} (hx : x ∈ S) (z : ∀ n, W n) {m : ℝ}
    (hq : ∀ᶠ n in atTop, ∀ y ∈ S, 0 ≤ q n y)
    (hr : ∀ᶠ n in atTop, ∀ y w, 0 ≤ r n y w)
    (hl : ∀ b < m, ∃ d > b, ∀ᶠ n in atTop, ∀ y ∈ S, d ≤ q n y)
    (ht : Tendsto (fun n => q n x) atTop (𝓝 m))
    (he : Tendsto (fun n => r n x (z n)) atTop (𝓝 0)) :
    Tendsto (full q r S) atTop (𝓝 m) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨d, hbd, hd⟩ := hl b hb
    filter_upwards [hd, hr] with n hn hn'
    refine lt_of_lt_of_le hbd (le_minimum (S := S ×ˢ univ) ⟨(x, z n), hx, trivial⟩ ?_)
    exact fun y hy => le_add_of_le_of_nonneg (hn _ hy.1) (hn' _ _)
  · intro b hb
    have hh := ht.add he
    rw [add_zero] at hh
    filter_upwards [hq, hr, hh.eventually (gt_mem_nhds hb)] with n hn hn' hn''
    exact lt_of_le_of_lt
      (minimum_le (fun y hy => add_nonneg (hn _ hy.1) (hn' _ _))
        (show (x, z n) ∈ S ×ˢ univ from ⟨hx, trivial⟩)) hn''

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T : Type*} [TopologicalSpace T] {Q : T → V → ℝ} {t : T} {u : ℕ → T}

/-- Positive limiting local block, with no positivity requirement on the
unconstrained exterior except positivity of the discarded terms. -/
theorem full_strict_limit (hc : ∀ x, ContinuousAt (Function.uncurry Q) (t,x))
    (hs : ∀ r (a : ℝ) x, Q r (a • x) = a ^ 2 * Q r x)
    (hq : Form (Q t)) (hp : Strict (Q t)) (hu : Tendsto u atTop (𝓝 t))
    {S : Set V} (hclosed : IsClosed S) (hne : S.Nonempty)
    {r : ∀ n, V → W n → ℝ} (hr : ∀ᶠ n in atTop, ∀ y w, 0 ≤ r n y w)
    (z : ∀ n, W n) (he : ∀ x ∈ S, Tendsto (fun n => r n x (z n)) atTop (𝓝 0)) :
    Tendsto (full (Q ∘ u) r S) atTop (𝓝 (minimum (Q t) S)) := by
  obtain ⟨x, hx, hm⟩ := attained hq hp hclosed hne
  apply full_tendsto hx z _ hr (fun _ => lower_stable hc hs hq hp hu hne) _ (he x hx)
  · filter_upwards [eventual_comparison hc hs hp hu (show (0:ℝ) < 1 from one_pos)] with n hn y _
    simpa using hn y
  · rw [hm]
    exact (hc x).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Singular case, for either input with a zero-energy product lift. -/
theorem full_zero_limit {q : ℕ → V → ℝ} {r : ∀ n, V → W n → ℝ} {S : Set V}
    {x : V} (hx : x ∈ S) (z : ∀ n, W n)
    (hq : ∀ᶠ n in atTop, ∀ y ∈ S, 0 ≤ q n y)
    (hr : ∀ᶠ n in atTop, ∀ y w, 0 ≤ r n y w)
    (ht : Tendsto (fun n => q n x) atTop (𝓝 0))
    (he : Tendsto (fun n => r n x (z n)) atTop (𝓝 0)) :
    Tendsto (full q r S) atTop (𝓝 0) :=
  full_tendsto hx z hq hr (fun _ hb => ⟨0, hb, hq⟩) ht he

end
end FQHEResearch.StaticD03