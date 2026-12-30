import FQHEResearch.StaticD03Expand
import FQHEResearch.StaticD03Annihilate

/-! Explicit Gaussian channel decomposition of the planar two-body form. -/

namespace FQHEResearch.StaticD03.Chart
open StaticD01
noncomputable section

variable {ι : Type} [Fintype ι]

def jetMode (u : ι → Pair) (k h : ℕ) (i : ι × Side) :=
  exponent (monomial (u i.1) i.2) k h 0 0

def amplitude (u : ι → Pair) (x : ι → ℝ) (k h : ℕ) (i : ι × Side) :=
  x i.1 * scale (u i.1) i.2 0 * planeJet (monomial (u i.1) i.2) k h

theorem powers_bar (o : Orb) (b : Bool) : (powers o b).bar ≤ 1 := by
  unfold powers
  split_ifs <;> simp

omit [Fintype ι] in
theorem jetMode_bar (u : ι → Pair) (k h : ℕ) (i : ι × Side) :
    (jetMode u k h i).bar ≤ 2 := by
  have := powers_bar (u i.1).1 i.2.1
  have := powers_bar (u i.1).2 i.2.2
  simp only [jetMode, exponent, monomial]
  omega

def jetNorm (u : ι → Pair) (x : ι → ℝ) (k h : ℕ) :=
  gaussianNorm (jetMode u k h) (amplitude u x k h)

theorem jetNorm_nonneg (u : ι → Pair) (x : ι → ℝ) (k h : ℕ) :
    0 ≤ jetNorm u x k h := gaussian_nonneg _ (jetMode_bar u k h) _

theorem contact_gram (p : ℕ) (u : ι → Pair) (x : ι → ℝ) :
    quad (fun a b => contact p a b 0) u x =
      planeWeight p * ∑ o : Order p, jetNorm u x o.val.1.val o.val.2.val := by
  unfold contact
  rw [weight_zero, quad_scale, quad_combine
    (fun a b => ∑ o : Order p, overlap a b o.val.1.val o.val.2.val 0)
    monomial (fun a i => scale a i 0)]
  rw [quad_sum (fun o : Order p => fun a b => overlap a b o.val.1.val o.val.2.val 0)]
  congr 1
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [jetNorm, gaussianNorm, quad, overlap_zero, amplitude, jetMode]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem contact_nonneg (p : ℕ) (u : ι → Pair) (x : ι → ℝ) :
    0 ≤ quad (fun a b => contact p a b 0) u x := by
  rw [contact_gram]
  exact mul_nonneg (planeWeight_pos p).le (Finset.sum_nonneg fun _ _ => jetNorm_nonneg _ _ _ _)

theorem contact_kernel (p : ℕ) (u : ι → Pair) (x : ι → ℝ) :
    quad (fun a b => contact p a b 0) u x = 0 ↔
      ∀ k h, k+h < p → jetNorm u x k h = 0 := by
  rw [contact_gram, mul_eq_zero, or_iff_right (planeWeight_pos p).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => jetNorm_nonneg _ _ _ _)]
  exact ⟨fun h k b hkb => h ⟨(⟨k,by omega⟩, ⟨b,by omega⟩),hkb⟩ (Finset.mem_univ _),
    fun h o _ => h _ _ o.property⟩

end
end FQHEResearch.StaticD03.Chart