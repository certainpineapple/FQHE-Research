import FQHEResearch.StaticD07TraceBound
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A scalar projection onto the rationals is useful only for proving
existence. The actual threshold computation uses the rational inequalities. -/

namespace FQHEResearch.StaticD07
noncomputable section

def FromQ (x : ℝ) := ∃ r : ℚ, (r : ℝ) = x

namespace FromQ
variable {a b : ℝ}

theorem zero : FromQ 0 := ⟨0, Rat.cast_zero⟩
theorem one : FromQ 1 := ⟨1, Rat.cast_one⟩
theorem nat (n : ℕ) : FromQ n := ⟨n, by simp⟩
theorem int (n : ℤ) : FromQ n := ⟨n, by simp⟩

theorem add (ha : FromQ a) (hb : FromQ b) : FromQ (a+b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r+s,by simp⟩

theorem sub (ha : FromQ a) (hb : FromQ b) : FromQ (a-b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r-s,by simp⟩

theorem mul (ha : FromQ a) (hb : FromQ b) : FromQ (a*b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r*s,by simp⟩

theorem div (ha : FromQ a) (hb : FromQ b) : FromQ (a/b) := by
  obtain ⟨r,rfl⟩ := ha
  obtain ⟨s,rfl⟩ := hb
  exact ⟨r/s,by simp⟩

theorem pow (ha : FromQ a) (n : ℕ) : FromQ (a^n) := by
  obtain ⟨r,rfl⟩ := ha
  exact ⟨r^n,by simp⟩

theorem sum {ι : Type*} [Fintype ι] {x : ι → ℝ} (h : ∀ i, FromQ (x i)) :
    FromQ (∑ i, x i) := by
  choose r hr using h
  exact ⟨∑ i, r i, by simp [Rat.cast_sum, hr]⟩

theorem prod {ι : Type*} [Fintype ι] {x : ι → ℝ} (h : ∀ i, FromQ (x i)) :
    FromQ (∏ i, x i) := by
  choose r hr using h
  exact ⟨∏ i, r i, by simp [Rat.cast_prod, hr]⟩

theorem project : ∃ f : ℝ →ₗ[ℚ] ℝ, (∀ x, FromQ (f x)) ∧ ∀ a, FromQ a → f a = a := by
  let i := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective i := fun _ _ h => Rat.cast_injective h
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨i.comp r, fun x => ⟨r x,rfl⟩, ?_⟩
  rintro _ ⟨q,rfl⟩
  exact congrArg i (LinearMap.congr_fun hr q)

theorem scalar (ha : FromQ a) (f : ℝ →ₗ[ℚ] ℝ) (x : ℝ) : f (a*x) = a*f x := by
  obtain ⟨q,rfl⟩ := ha
  simpa [Rat.smul_def] using f.map_smul q x

end FromQ
end
end FQHEResearch.StaticD07
