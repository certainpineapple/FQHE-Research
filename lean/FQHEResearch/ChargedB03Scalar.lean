import FQHEResearch.ChargedB03Minimum
import FQHEResearch.ChargedB03Outer

/-! The labelled coefficients are on the first possible total
degree, so spectator factors contribute only their constant term. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainSixDirectionPolynomials
open JainA02FluxBasis JainA02PhysicalHilbert JainA01OriginalHamiltonian JainA05LocalKernel

variable {m N M q : ℕ} {F : P 5}

theorem read_mul (hf : Ordered m 1 F) (R : P 5) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    read m (R * F) a b = constantCoeff R * read m F a b := by
  classical
  rw [read,coeff_mul,Finset.sum_eq_single_of_mem (0,lab m a b)
    (Finset.mem_antidiagonal.mpr (zero_add _))]
  · rfl
  rintro ⟨d,e⟩ hde hn
  by_contra hne
  have h := (hf e (right_ne_zero_of_mul hne)).2.2.2.2
  have hs : d+e = lab m a b := Finset.mem_antidiagonal.mp hde
  have he (i) := DFunLike.congr_fun hs i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  have h4 := he 4
  have h5 := he 5
  simp [lab,exp6_apply] at h0 h1 h2 h3 h4 h5
  have hd : d = 0 := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [hd,zero_add] at hs
  exact hn (Prod.ext hd hs)

theorem test_mul (hf : Ordered m 1 F) (R : P 5) :
    test (m+1) (R * F) = constantCoeff R * test (m+1) F := by
  have h : 0 ≤ (1:ℕ) := Nat.zero_le _
  rw [test_eq,test_eq,read_mul hf R h h,read_mul hf R h le_rfl,read_mul hf R le_rfl le_rfl]
  ring

theorem off_mask (e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1)) (c : ℂ) (y : Fin (q+1) → ℂ)
    {f : FluxSpace N M} (hf : f.val ∈ K N (m+1))
    (hq : ∀ S, QAt (m+1) S (physicalEquiv _ _ f) = 0)
    {Q : P N} (he : f.val = Delta N ^ m * Q) (hy : eval y (mask q c) ≠ 0) :
    test (m+1) (Delta 5 ^ m * freeze e c y Q) = 0 := by
  obtain ⟨R,hr,hR⟩ := freeze_delta e c y hy m
  have hk := residual_K (residual_of_division (p:=m+1) (by omega) hf he)
  have hs := seed_of_K (freeze_K e c y hk)
  have ht := freeze_test e c y (Nat.succ_pos m) hf hq
  rw [he,map_mul,hR,mul_assoc,test_mul (transfer hs.order m).1] at ht
  exact (mul_eq_zero.mp ht).resolve_left hr

end FQHEResearch.SingleHole.Six
