import FQHEResearch.StaticD03Cross
import Mathlib.Data.Nat.Choose.Bounds

/-! Polynomial growth bounds for the moving exponents of a mixed
north-south pair. Constants can be absorbed by one more power of N. -/

namespace FQHEResearch.StaticD03.Sphere
open Filter Topology
noncomputable section

def Tame (f : ℕ → ℝ) := ∃ k : ℕ, ∀ᶠ n : ℕ in atTop, |f n| ≤ (n:ℝ)^k

namespace Tame

variable {f g : ℕ → ℝ}

theorem of_le (hg : Tame g) (h : ∀ᶠ n : ℕ in atTop, |f n| ≤ |g n|) : Tame f := by
  obtain ⟨k,hk⟩ := hg
  exact ⟨k,(h.and hk).mono (fun _ hh => hh.1.trans hh.2)⟩

theorem const (c : ℝ) : Tame (fun _ => c) := by
  refine ⟨1, ?_⟩
  simp only [pow_one]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |c|)

theorem nat : Tame (fun n => (n:ℝ)) :=
  ⟨1,Eventually.of_forall fun _ => by simp⟩

theorem inv : Tame (fun n : ℕ => (1:ℝ)/n) := by
  refine ⟨0,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonneg (by positivity), pow_zero]
  exact (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by simpa)

theorem mul (hf : Tame f) (hg : Tame g) : Tame (fun n => f n * g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,?_⟩
  filter_upwards [hi,hj] with n hn hm
  rw [abs_mul, pow_add]
  exact mul_le_mul hn hm (abs_nonneg _) (by positivity)

theorem add (hf : Tame f) (hg : Tame g) : Tame (fun n => f n + g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨max i j + 1,?_⟩
  filter_upwards [hi,hj,eventually_ge_atTop 2] with n hn hm h
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast h
  have h₁ : (1:ℝ) ≤ n := by linarith
  rw [pow_succ]
  refine (abs_add_le _ _).trans ((add_le_add
    (hn.trans (pow_le_pow_right₀ h₁ (le_max_left i j)))
    (hm.trans (pow_le_pow_right₀ h₁ (le_max_right i j)))).trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem neg (hf : Tame f) : Tame (fun n => -f n) :=
  hf.of_le (Eventually.of_forall fun _ => by simp)

theorem sub (hf : Tame f) (hg : Tame g) : Tame (fun n => f n - g n) :=
  hf.add hg.neg

theorem pow (hf : Tame f) (k : ℕ) : Tame (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type} (T : Finset ι) (v : ℕ → ι → ℝ) (h : ∀ i, Tame (fun n => v n i)) :
    Tame (fun n => ∑ i ∈ T, v n i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {ι : Type} (T : Finset ι) (v : ℕ → ι → ℝ) (h : ∀ i, Tame (fun n => v n i)) :
    Tame (fun n => ∏ i ∈ T, v n i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Tame
end
end FQHEResearch.StaticD03.Sphere