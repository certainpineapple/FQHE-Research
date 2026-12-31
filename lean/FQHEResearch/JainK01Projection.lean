import FQHEResearch.JainK01Rows
import FQHEResearch.JainK01Alternant
import FQHEResearch.JainA02AlgebraicZeroUpper

/-! Paper II, (II.1). Apply the integral projection matrix in every
tensor factor of the Jastrow polynomial times the filled shell. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainK01Projection
open FQHEResearch
open JainK01Tensor JainK01Sphere JainK01Rows JainK01Alternant
open JainA02PhysicalDelta JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalAdjoint
open JainA02DegreeBudget JainA02AlgebraicZeroUpper JainA08Orbit JainA08Occupation

variable {N n M p : ℕ}

abbrev Shell (N n : ℕ) := Index N ≃ Fin n × Fin 3

def flux (n p : ℕ) := p*(3*n-1)+n-3

theorem shell_count (s : Shell N n) : N+1 = 3*n := by
  simpa [Index,mul_comm] using Fintype.card_congr s

noncomputable def filled (n : ℕ) (hn : 3 ≤ n) : Shell (3*n-1) n :=
  Fintype.equivOfCardEq (by simp [Index]; omega)

noncomputable def physicalRow (M : ℕ) (l : Fin n × Fin 3) : Row :=
  fun b x => if hx : x < M+1 then basisCoeff M (b+l.1.val) l.2 ⟨x,hx⟩ else 0

noncomputable def shellRow (M : ℕ) (l : Fin n × Fin 3) : Row :=
  shift l.1.val (projected M l.2)

theorem shellRow_mem (M : ℕ) (l : Fin n × Fin 3) : shellRow M l ∈ rows :=
  shift_mem _ (projected_mem _ _)

/-- The upper tail outside the LLL flux cap vanishes without
discarding any output coordinate of a differential row. -/
theorem row_tail (M k x : ℕ) (r : Fin 3) (hk : k ≤ M+2) (hx : M < x) :
    projected M r k x = 0 := by
  rw [projected]
  split
  next he =>
    fin_cases r <;> simp only at he
    · rcases (show x = M+1 ∨ x = M+2 by omega) with h|h <;> simp [weight,h] <;> ring
    · rw [show x = M+1 by omega]
      simp [weight]
    · omega
  next => rfl

theorem row_scaled (M b x : ℕ) (l : Fin n × Fin 3) (hk : b+l.1.val ≤ M+2) :
    scale M * physicalRow M l b x = shellRow M l b x := by
  unfold physicalRow
  split
  next hx => exact actual_projection M _ _ ⟨x,hx⟩
  next hx =>
    rw [mul_zero]
    exact (row_tail _ _ _ _ hk (by omega : M < x)).symm

theorem input_bound (s : Shell N n) (hn : 3 ≤ n) (p : ℕ)
    (d : Index N →₀ ℕ) (hd : d ∈ (Delta N ^ p).support)
    (i : Index N) (l : Fin n × Fin 3) : d i+l.1.val ≤ flux n p+2 := by
  have h := monomial_le_degreeOf i hd
  rw [degree_pow_exact _ _ (Delta_ne _) _,Delta_coordinate_degree] at h
  have he := shell_count s
  unfold flux
  rw [show 3*n-1 = N by omega]
  omega

noncomputable def wave (s : Shell N n) (p : ℕ) : FluxSpace N (flux n p) :=
  vectorPoly fun a => slater (physicalRow (flux n p) ∘ s) (Delta N ^ p) (fun i => (a i).val)

theorem wave_all (s : Shell N n) (p : ℕ) :
    coordinates N (wave s p).val = slater (physicalRow (flux n p) ∘ s) (Delta N ^ p) := by
  funext x
  by_cases h : ∀ i, x i < flux n p + 1
  · let a : Config N (flux n p) := fun i => ⟨x i,h i⟩
    exact congrFun (coeff_vectorPoly _) a
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : coordinates N (wave s p).val x = 0 := by
      by_contra hn
      have hb := monomial_le_degreeOf i (mem_support_iff.mpr
        (show coeff (exponent x) (wave s p).val ≠ 0 from hn))
      exact hi (Nat.lt_succ_of_le (hb.trans ((wave s p).prop i)))
    rw [hz,slater,Finset.sum_apply]
    symm
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Pi.smul_apply,apply_sum]
    suffices (∑ d ∈ (Delta N ^ p).support, coeff d (Delta N ^ p) *
        ∏ j, physicalRow (flux n p) (s (σ j)) (d j) (x j)) = 0 by
      simp only [Function.comp_apply,this,smul_zero]
    refine Finset.sum_eq_zero fun d _ => mul_eq_zero_of_right _ ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [physicalRow,hi])

end FQHEResearch.JainK01Projection
