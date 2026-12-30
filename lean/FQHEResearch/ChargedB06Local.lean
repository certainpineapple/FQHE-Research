import FQHEResearch.ChargedB06Dressing
import FQHEResearch.ChargedB06Subset
import FQHEResearch.JainA02OriginalSinglet

/-! Degree, flux and kernel under removal of the common factor.
All the support bounds of B.29 follow from the physical H₀ equations. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalDelta
open JainA02HighestWeightDegree JainA02GlobalRaise JainA02OriginalSinglet
open JainA05LocalKernel JainA02PhysicalH0 JainA08Occupation JainA02PhysicalHilbert

variable {n p f D : ℕ} {v : P n}

def shift (n p : ℕ) := (p-1) * (n+1).choose 2

theorem dress_euler (v : P n) (p : ℕ) (a : ℂ) :
    globalEuler (dress n p v) = C (↑(shift n p)+a) * dress n p v ↔
    globalEuler v = C a * v := by
  have he := Euler_pow _ _ (Euler_Delta n) (p-1)
  change globalEuler (Delta n ^ (p-1) * v) = C _ * (Delta n ^ (p-1) * v) ↔ _
  rw [shift, Nat.cast_mul]
  refine ⟨fun h => ?_, Euler_mul _ _ _ _ he⟩
  letI : NoZeroDivisors (P n) := finiteMvPolynomial_noZeroDivisors ℂ _
  apply mul_left_cancel₀ (pow_ne_zero (p-1) (Delta_ne n))
  unfold globalEuler at *
  rw [vector_mul,he,map_add,add_mul, mul_assoc] at h
  rw [mul_left_comm (Delta n ^ (p-1))]
  exact add_left_cancel h

theorem Leading.euler (hv : Leading f D v) : globalEuler v = C (D:ℂ)*v := by
  ext a
  rw [globalEuler, vector_euler_coeff, coeff_C_mul]
  by_cases ha : coeff a v = 0
  · simp [ha]
  · rw [show subsetDegree Finset.univ a = D from (hv.support a ha).degree]

theorem leading_of_local (hn : n+1 ≤ 8) (hp : 1 ≤ p)
    (hv : dress n p v ∈ K n p) (hf : dress n p v ∈ FluxSpace n ((p-1)*n+f))
    (hr : globalRaise (dress n p v) = 0) (he : globalEuler v = C (D:ℂ) * v) :
    Leading f D v := by
  have hQ : Residual v := residual_of_division hp hv rfl
  refine ⟨hQ.sym, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, euler_eigen_degree _ _ _ he a ha, ?_⟩
    · have hne : v ≠ 0 := fun hz => ha (by rw [hz,coeff_zero])
      have hcap : v ∈ FluxSpace n f := by
        intro i
        have h := hf i
        rw [quotient_degree (p:=p) (f:=dress n p v) (Q:=v) rfl hne i] at h
        exact Nat.le_of_add_le_add_left h
      obtain ⟨b,rfl⟩ := support_config ⟨v,hcap⟩ a ha
      exact fun i => ⟨Nat.zero_le _, Nat.le_of_lt_succ (b i).isLt⟩
    · intro S hS
      rw [show 1+S.card-1 = S.card by omega, Nat.sub_self, Nat.zero_add]
      exact Radial.subset_floor hn hQ a ha hS
  · rw [dress_raising, map_eq_zero_iff _ (dress_injective n p)] at hr
    simpa only [globalRaise, clusterRaise, vectorField, pow_zero, one_mul] using hr

theorem H0_iff_leading (hn : n+1 ≤ 8) (hp : 1 ≤ p)
    (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (w : FluxSpace n ((p-1)*n+f)) :
    (Statistics p w.val ∧ H0 p g (physicalEquiv _ _ w) = 0 ∧ globalRaise w.val = 0 ∧
      globalEuler w.val = C (↑(shift n p)+(D:ℂ)) * w.val) ↔
    ∃ u, Leading f D u ∧ w.val = dress n p u := by
  constructor
  · rintro ⟨hs,hh,hr,he⟩
    have hk := (K_physical p g hg w).mpr ⟨hs,hh⟩
    obtain ⟨u,hu,_⟩ := K_division hp hk
    change w.val = dress n p u at hu
    have hf := w.property
    rw [hu] at hk hf hr he
    exact ⟨u,leading_of_local hn hp hk hf hr ((dress_euler _ _ _).mp he),hu⟩
  · rintro ⟨u,h,hu⟩
    have hk := (K_physical p g hg w).mp (hu.symm ▸ h.local hp)
    refine ⟨hk.1,hk.2,?_,?_⟩
    · rw [hu,dress_raising,h.raising,map_zero]
    · rw [hu]; exact (dress_euler _ _ _).mpr h.euler

end FQHEResearch.ChargedB06
