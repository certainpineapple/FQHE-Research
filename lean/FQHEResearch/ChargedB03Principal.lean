import FQHEResearch.ChargedB03Minimum
import FQHEResearch.ChargedB03Jets

/-! Taking the homogeneous part of degree 18 preserves the test
after multiplication by any power of the local Vandermonde. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02OffsetScaling
open JainA02HighestWeightDegree JainSixDirectionPolynomials JainA09Slice JainA05LocalKernel

variable {F : P 5} {m : ℕ}

noncomputable def initial (F : P 5) := slice Finset.univ 18 F

theorem initial_eval (F : P 5) (u : Fin 6 → ℂ) :
    eval u (initial F) = (line 0 u F).coeff 18 := by
  have he : line 0 u F = (offsetScale Finset.univ F).map (eval u) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [line,offsetScale]
    | add f g hf hg => rw [map_add,map_add,Polynomial.map_add,hf,hg]
    | mul_X f i hf =>
      rw [map_mul,map_mul,Polynomial.map_mul,hf]
      simp [line,offsetScale]
  rw [he,Polynomial.coeff_map]
  rfl

theorem initial_read (F : P 5) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    read 0 (initial F) a b = read 0 F a b := by
  rw [read,initial,coeff_slice,if_pos]
  · rfl
  unfold subsetDegree
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 0+(0+(0+2+a+(0+4-a+(0+5+b+(0+7-b))))) = 18
  omega

theorem initial_test (hf : F ∈ K 5 1) (m : ℕ) :
    test (m+1) (Delta 5 ^ m * initial F) = test (m+1) (Delta 5 ^ m * F) := by
  have hh : Seed (initial F) := seed_of_K (slice_mem hf 18)
  obtain ⟨_,a,b,_,d⟩ := transfer hh.order m
  obtain ⟨_,a',b',_,d'⟩ := transfer (seed_of_K hf).order m
  have h : 0 ≤ (1:ℕ) := Nat.zero_le _
  rw [test_eq,test_eq,a,b,d,a',b',d',initial_read F h h,initial_read F h le_rfl,
    initial_read F le_rfl h,initial_read F le_rfl le_rfl]

end FQHEResearch.SingleHole.Six
