import FQHEResearch.StaticD07LocalRat

/-! Rationality and attainment in D.48. Both costs use unnormalized
Slaters. The two norm ratios use the very same lifts and input norms. -/

namespace FQHEResearch.StaticD07
open StaticD03
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def ratioA (A : Block ι) (x : ι → ℝ) := mass (A.metric 0) x / A.normSq 0

def ratioAB (A : Block ι) (B : Block κ) (z : ι → κ → ℝ) :=
  (∑ i, ∑ j, A.metric 0 i * B.metric 0 j * z i j ^ 2) / (A.normSq 0 * B.normSq 0)

structure Radii (A : Block ι) (B : Block κ) (R : ℝ) : Prop where
  floor : 4 ≤ R
  single : ∃ x ∈ fixed A.low A.input, minimum (A.contact 0) (fixed A.low A.input) =
    A.contact 0 x ∧ ratioA A x ≤ R
  both : ∃ z ∈ Block.allowed A B, minimum (Block.internal A B 0) (Block.allowed A B) =
    Block.internal A B 0 z ∧ ratioAB A B z ≤ R

theorem rational_data {A : Block ι} {B : Block κ}
    (hA : RationalBlock A) (hB : RationalBlock B) (hs : Strict (A.contact 0)) :
    FromQ (Block.plane A B - A.alone) ∧ ∃ R : ℚ, Radii A B R := by
  obtain ⟨x,hx,hm⟩ := attained A.planar hs (fixed_closed A.low A.input)
    ⟨A.input, fun _ _ => rfl⟩
  obtain ⟨z,hz,hn⟩ := attained (joint_form A.planar B.planar A.metric_pos B.metric_pos)
    (Block.internal_strict _ _ hs) (both_closed A.low B.low A.input B.input)
    (both_nonempty _ _ _ _)
  change minimum (Block.internal A B 0) (Block.allowed A B) = Block.internal A B 0 z at hn
  have h₁ := hA.single_rat hs hx hm
  have h₂ := hA.joint_rat hB hs hz hn
  have ha : FromQ (A.normSq 0) := hA.mass_rat hA.input
  have hb : FromQ (B.normSq 0) := hB.mass_rat hB.input
  constructor
  · have he : FromQ (Block.internal A B 0 z) :=
      FromQ.add (FromQ.sum fun j => (hB.weight j).mul (hA.cost_rat (fun i => h₂ i j)))
        (FromQ.sum fun i => (hA.weight i).mul (hB.cost_rat (h₂ i)))
    rw [Block.plane, Block.alone, hm, hn]
    exact (he.div (ha.mul hb)).sub ((hA.cost_rat h₁).div ha)
  obtain ⟨a,h₃⟩ : FromQ (ratioA A x) := (hA.mass_rat h₁).div ha
  obtain ⟨b,h₄⟩ : FromQ (ratioAB A B z) :=
    (FromQ.sum fun i => FromQ.sum fun j =>
      ((hA.weight i).mul (hB.weight j)).mul ((h₂ i j).pow 2)).div (ha.mul hb)
  refine ⟨max 4 (max a b), ?_⟩
  rw [Rat.cast_max, Rat.cast_max, Rat.cast_ofNat, h₃, h₄]
  exact ⟨le_max_left _ _,⟨x,hx,hm,(le_max_left _ _).trans (le_max_right _ _)⟩,
    ⟨z,hz,hn,(le_max_right _ _).trans (le_max_right _ _)⟩⟩

end
end FQHEResearch.StaticD07
