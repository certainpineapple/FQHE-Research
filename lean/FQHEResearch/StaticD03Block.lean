import FQHEResearch.StaticD03Gap
import FQHEResearch.StaticD03Global

/-! Pole-local blocks in a flux-independent orbital basis. Parameter 0
denotes the plane and 1/N the sphere. No hypothesis on convergence of
Schur complements or of their inverses is used. -/

namespace FQHEResearch.StaticD03
open Filter Topology Set
noncomputable section

structure Block (ι : Type) [Fintype ι] where
  low : Set ι
  input : ι → ℝ
  support : Low low input
  visible : ∃ i ∈ low, input i ≠ 0
  metric : ℝ → ι → ℝ
  metric_pos : ∀ i, 0 < metric 0 i
  metric_cont : ∀ i, ContinuousAt (fun t => metric t i) 0
  contact : ℝ → (ι → ℝ) → ℝ
  planar : Form (contact 0)
  scale : ∀ t (a : ℝ) x, contact t (a • x) = a ^ 2 * contact t x
  regular : ∀ x, ContinuousAt (Function.uncurry contact) (0,x)
  positive : ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ contact (1/n) x

namespace Block
variable {ι κ : Type} [Fintype ι] [Fintype κ] (A : Block ι) (B : Block κ)

def normSq (t : ℝ) := mass (A.metric t) A.input

def allowed := both A.low B.low A.input B.input

def internal (t : ℝ) := joint (A.contact t) (B.contact t) (A.metric t) (B.metric t)

def plane := minimum (internal A B 0) (allowed A B) / (A.normSq 0 * B.normSq 0)

def alone := minimum (A.contact 0) (fixed A.low A.input) / A.normSq 0

theorem norm_pos : 0 < A.normSq 0 :=
  mass_pos A.metric_pos (let ⟨i,_,h⟩ := A.visible; ⟨i,h⟩)

theorem norm_limit : Tendsto (fun n : ℕ => A.normSq (1/n)) atTop (𝓝 (A.normSq 0)) := by
  unfold normSq mass
  exact tendsto_finset_sum _ fun i _ =>
    ((A.metric_cont i).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).mul tendsto_const_nhds

theorem internal_scale (t r : ℝ) (x : ι → κ → ℝ) :
    internal A B t (r • x) = r ^ 2 * internal A B t x := by
  unfold internal joint
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [show (fun i => (r • x) i j) = r • (fun i => x i j) from rfl, A.scale, mul_left_comm]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, B.scale, mul_left_comm]

theorem internal_regular (x : ι → κ → ℝ) :
    ContinuousAt (Function.uncurry (internal A B)) (0,x) := by
  apply Tendsto.add
  · apply tendsto_finset_sum
    intro j _
    have hm : Continuous (fun z : ℝ × (ι → κ → ℝ) => (z.1, fun i => z.2 i j)) :=
      continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
    exact ((B.metric_cont j).tendsto.comp continuousAt_fst.tendsto).mul
      ((A.regular (fun i => x i j)).tendsto.comp (hm.tendsto (0,x)))
  · apply tendsto_finset_sum
    intro i _
    have hm : Continuous (fun z : ℝ × (ι → κ → ℝ) => (z.1, z.2 i)) :=
      continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)
    exact ((A.metric_cont i).tendsto.comp continuousAt_fst.tendsto).mul
      ((B.regular (x i)).tendsto.comp (hm.tendsto (0,x)))

theorem internal_form : Form (internal A B 0) :=
  joint_form A.planar B.planar A.metric_pos B.metric_pos

theorem internal_strict (hp : Strict (A.contact 0)) : Strict (internal A B 0) :=
  joint_strict A.planar hp B.planar A.metric_pos B.metric_pos

theorem plane_passive (hp : Strict (A.contact 0)) (hz : B.contact 0 B.input = 0) :
    plane A B = A.alone := by
  unfold plane internal allowed alone
  rw [passive_minimum A.planar hp B.planar A.metric_pos B.metric_pos B.support hz]
  change B.normSq 0 * _ / _ = _
  have ha := A.norm_pos
  have hb := B.norm_pos
  field_simp
  ring

theorem plane_gap (hp : Strict (A.contact 0)) (hbare : 0 < B.contact 0 B.input) :
    0 < plane A B - A.alone := by
  have h := gap_pos A.planar hp B.planar A.metric_pos B.metric_pos A.visible B.support hbare
  rw [sub_pos] at h ⊢
  unfold plane alone
  rw [div_lt_div_iff₀ A.norm_pos (mul_pos A.norm_pos B.norm_pos)]
  change B.normSq 0 * _ < minimum (internal A B 0) (allowed A B) at h
  linarith only [mul_lt_mul_of_pos_right h A.norm_pos]

end Block
end
end FQHEResearch.StaticD03