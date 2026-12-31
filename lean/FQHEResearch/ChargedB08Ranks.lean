import FQHEResearch.ChargedB08Zero

/-! Dimensions of successive quotients. The telescope bounds partial
sums even when the promotion filtration has not yet exhausted Z. -/

namespace FQHEResearch.Promotion
open ManyHoles JainA02FluxBasis

variable {s h p a b : ℕ}

theorem Z_finite (s h p : ℕ) : FiniteDimensional ℂ (Z s h p) := by
  letI : FiniteDimensional ℂ (FluxSpace (q s h) (flux s h p)) :=
    (fluxCoeffEquiv (q s h) (flux s h p)).symm.finiteDimensional
  exact Submodule.finiteDimensional_of_le (S₂:=FluxSpace (q s h) (flux s h p))
    fun f hf => by obtain ⟨hv,_⟩ := ((zeroMode_iff (k:=q s h) (M:=flux s h p) (p:=p)).mp hf).2; exact hv

theorem level_finite (s h p a : ℕ) : FiniteDimensional ℂ (level s h p a) := by
  letI := Z_finite s h p
  exact Submodule.finiteDimensional_of_le (level_le s h p a)

noncomputable def dimension (s h p a : ℕ) := Module.finrank ℂ (level s h p a)
noncomputable def total (s h p : ℕ) := Module.finrank ℂ (Z s h p)

noncomputable def increment (s h p : ℕ) : ℕ → ℕ
  | 0 => dimension s h p 0
  | r+1 => dimension s h p (r+1) - dimension s h p r

theorem dimension_mono (hab : a ≤ b) : dimension s h p a ≤ dimension s h p b := by
  letI := level_finite s h p b
  exact Submodule.finrank_mono (level_mono hab)

theorem dimension_le (s h p a : ℕ) : dimension s h p a ≤ total s h p := by
  letI := Z_finite s h p
  exact Submodule.finrank_mono (level_le s h p a)

theorem increment_zero (s h : ℕ) (hp : 1 ≤ p) : increment s h p 0 = cfCount s h := by
  rw [increment,dimension,level_zero s h hp,CF_finrank _ _ _ hp]

theorem increment_sum (s h p a : ℕ) :
    ∑ j ∈ Finset.range (a+1), increment s h p j = dimension s h p a := by
  induction a with
  | zero => simp [increment]
  | succ a ih =>
    rw [Finset.sum_range_succ,ih,increment,Nat.add_sub_of_le (dimension_mono (Nat.le_succ a))]

theorem strict_step (ha : 0 < increment s h p (a+1)) :
    level s h p a < level s h p (a+1) := by
  apply lt_of_le_of_ne (level_mono (Nat.le_succ _))
  intro hEq
  have he := congrArg (fun W : Submodule ℂ (State (q s h)) => Module.finrank ℂ W) hEq
  change dimension s h p a = dimension s h p (a+1) at he
  rw [increment,he,Nat.sub_self] at ha
  omega

theorem coverage_iff (s h p a : ℕ) :
    level s h p a = Z s h p ↔ dimension s h p a = total s h p := by
  letI := Z_finite s h p
  exact ⟨fun he => by rw [dimension,he,total],fun he =>
    Submodule.eq_of_le_of_finrank_eq (level_le s h p a) he⟩

end FQHEResearch.Promotion
