import FQHEResearch.StaticD03Occupation
import FQHEResearch.StaticD03Block

/-! A coordinate block built from the explicit chart matrix entries. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

variable {s : ℕ} {ι : Type} [Fintype ι] (p : ℕ) (words : ι → Word s)

def energy (t : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * entry p (words i) (words j) t * x j

theorem energy_regular (x : ι → ℝ) :
    ContinuousAt (Function.uncurry (energy p words)) (0,x) := by
  unfold ContinuousAt Function.uncurry energy
  have hx (i : ι) : ContinuousAt (fun z : ℝ × (ι → ℝ) => z.2 i) (0,x) :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have hu : Tendsto (fun z : ℝ × (ι → ℝ) => z.1) (𝓝 (0,x)) (𝓝 0) :=
    continuousAt_fst.tendsto
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((hx i).tendsto.mul ((entry_regular _ _ _).tendsto.comp hu)).mul (hx j).tendsto

theorem energy_scale (t c : ℝ) (x : ι → ℝ) :
    energy p words t (c • x) = c^2 * energy p words t x := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def lowest : Set ι := {i | ∀ j, (words i j).1 = false}

private theorem form_of_regular (q : ℝ → (ι → ℝ) → ℝ)
    (hs : ∀ a (b : ℝ) x, q a (b • x) = b^2 * q a x)
    (hc : ∀ x, ContinuousAt (Function.uncurry q) (0,x))
    (hp : ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ q (1/n) x) : Form (q 0) := by
    refine ⟨?_, hs 0, ?_⟩
    · exact continuous_iff_continuousAt.mpr fun x =>
        (hc x).tendsto.comp
          (show Tendsto (fun y => ((0:ℝ), y)) (𝓝 x) (𝓝 (0,x)) from
            tendsto_const_nhds.prodMk_nhds tendsto_id)
    · intro x
      have ht : Tendsto (fun n : ℕ => ((1:ℝ)/n,x)) atTop (𝓝 (0,x)) :=
        tendsto_one_div_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
      exact ge_of_tendsto ((hc x).tendsto.comp ht)
        (hp.mono fun _ h => h x)

/-- Finite-flux positivity is enough. Positivity on the disk follows by
taking limits of the unreduced forms, before minimization. -/
def block (a : ι → ℝ) (ha : Low (lowest words) a)
    (hv : ∃ i ∈ lowest words, a i ≠ 0)
    (hp : ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ energy p words (1/n) x) : Block ι where
  low := lowest words
  input := a
  support := ha
  visible := hv
  metric := fun t i => metric (words i) t
  metric_pos := fun i => metric_pos (words i)
  metric_cont := fun i => metric_regular (words i)
  contact := energy p words
  planar := form_of_regular _ (energy_scale p words) (energy_regular p words) hp
  scale := energy_scale p words
  regular := energy_regular p words
  positive := hp

end
end FQHEResearch.StaticD03.Chart