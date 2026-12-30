import FQHEResearch.StaticD03Block
import FQHEResearch.StaticD03Cross

/-! Local and exterior amplitudes after resolving pair magnetic momentum.
Only the restriction of discarded channels to a fixed polar lift enters
the upper bound. There is no bound on the exterior variable. -/

namespace FQHEResearch.StaticD03
open Filter Topology Set
noncomputable section

structure Exterior (V : Type) where
  free : ℕ → Type
  vacuum : ∀ n, free n
  residual : ∀ n, V → free n → ℝ
  nonneg : ∀ᶠ n in atTop, ∀ x z, 0 ≤ residual n x z
  expansion : ∀ x, ∃ m : ℕ, ∃ a : Fin m → CrossTerm,
    ∀ᶠ n in atTop, residual n x (vacuum n) = ∑ i, (a i).eval n

theorem Exterior.trial {V : Type} (E : Exterior V) (x : V) :
    Tendsto (fun n => E.residual n x (E.vacuum n)) atTop (𝓝 0) := by
  obtain ⟨m, a, h⟩ := E.expansion x
  exact (cross_sum_decay a).congr' (h.mono fun _ he => he.symm)

namespace Block
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : Block ι) (B : Block κ)
  (E : Exterior (ι → κ → ℝ))

def polar (n : ℕ) :=
  full (fun k => internal A B (1/k)) E.residual (allowed A B) n /
    (A.normSq (1/n) * B.normSq (1/n))

theorem polar_limit (hp : Strict (A.contact 0)) :
    Tendsto (polar A B E) atTop (𝓝 (plane A B)) := by
  have h := full_strict_limit (internal_regular A B) (internal_scale A B)
    (internal_form A B) (internal_strict A B hp) tendsto_one_div_atTop_nhds_zero_nat
    (both_closed A.low B.low A.input B.input) (both_nonempty _ _ _ _)
    E.nonneg E.vacuum (fun x _ => E.trial x)
  exact h.div (A.norm_limit.mul B.norm_limit) (mul_pos A.norm_pos B.norm_pos).ne'

theorem metric_eventually : ∀ᶠ n : ℕ in atTop, ∀ i, 0 < A.metric (1/n) i := by
  apply eventually_all.mpr
  intro i
  exact ((A.metric_cont i).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).eventually
    (lt_mem_nhds (A.metric_pos i))

theorem internal_nonneg : ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ internal A B (1/n) x := by
  filter_upwards [A.metric_eventually, B.metric_eventually, A.positive, B.positive]
    with n ha hb hu hv x
  exact add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (hb j).le (hu _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (hv _))

def HasZeroLift := ∃ x ∈ fixed A.low A.input, A.contact 0 x = 0

theorem zero_lift (hz : A.contact 0 A.input = 0) : A.HasZeroLift :=
  ⟨A.input, fun _ _ => rfl, hz⟩

/-- One fixed lift suffices, even if the finite-flux internal matrix changes rank. -/
theorem polar_zero (ha : A.HasZeroLift) (hb : B.HasZeroLift) :
    Tendsto (polar A B E) atTop (𝓝 0) := by
  obtain ⟨x,hx,h₁⟩ := ha
  obtain ⟨y,hy,h₂⟩ := hb
  have ht : Tendsto (fun n : ℕ => internal A B (1/n) (tensor x y)) atTop (𝓝 0) := by
    have he : internal A B 0 (tensor x y) = 0 := by
      rw [internal, joint_tensor A.planar B.planar, h₁, h₂, mul_zero, mul_zero, zero_add]
    have hu : Tendsto (fun n : ℕ => ((1:ℝ)/n, tensor x y)) atTop (𝓝 (0, tensor x y)) :=
      tendsto_one_div_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have ht' := (internal_regular A B (tensor x y)).tendsto.comp hu
    change Tendsto _ _ (𝓝 (internal A B 0 (tensor x y))) at ht'
    rw [he] at ht'
    exact ht'
  have h := full_zero_limit (q := fun n => internal A B (1/n)) (tensor_mem hx hy)
    E.vacuum ((internal_nonneg A B).mono fun _ hn x _ => hn x) E.nonneg ht (E.trial _)
  have hd := h.div (A.norm_limit.mul B.norm_limit) (mul_pos A.norm_pos B.norm_pos).ne'
  rw [zero_div] at hd
  exact hd

end Block
end
end FQHEResearch.StaticD03