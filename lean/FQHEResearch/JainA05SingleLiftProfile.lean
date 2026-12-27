import FQHEResearch.JainA05SingleLiftGrade
import FQHEResearch.JainA08GraphRootDelta

/-! At w = 0 the three remaining variables have a common monomial
times a Vandermonde power. Its coefficient on the lower prefix
face is one. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA08Graph JainA08Squeeze

abbrev Label := Fin 3 →₀ ℕ

noncomputable def profile (p k : ℕ) : Label :=
  Finsupp.equivFunOnFinite.symm (fun i => 2*p+k*i.val)

noncomputable def baseline (p k : ℕ) : P 2 :=
  (∏ i, X i^(2*p)) * Delta 2^k

theorem input_zero (p : ℕ) : input p 0 = baseline p p := by
  simp [input,baseline]

theorem profile_val (p k : ℕ) (i : Fin 3) : profile p k i = 2*p+k*i.val := rfl

private theorem profile_start (p : ℕ) :
    baseline p 0 = monomial (profile p 0) 1 := by
  rw [baseline,pow_zero,mul_one,monic_monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [profile_val,zero_mul,add_zero]

theorem baseline_initial (p k : ℕ) :
    PrefixLower (profile p k) (baseline p k) ∧ coeff (profile p k) (baseline p k) = 1 := by
  induction k with
  | zero =>
    rw [profile_start,coeff_monomial,if_pos rfl]
    refine ⟨?_,rfl⟩
    intro t ht _ _
    rw [coeff_monomial] at ht
    split at ht
    · rename_i h; rw [h]
    · contradiction
  | succ k ih =>
    have ha : profile p (k+1) = profile p k + stair 3 := by
      ext i
      change 2*p + (k+1)*i.val = 2*p+k*i.val+i.val
      ring
    have hb : baseline p (k+1) = baseline p k * Delta 2 := by
      rw [baseline,baseline,pow_succ,mul_assoc]
    obtain ⟨hl,hc⟩ := delta_stair 2
    rw [ha,hb,ih.1.coeff_mul hl,ih.2,hc,one_mul]
    exact ⟨ih.1.mul hl,rfl⟩

theorem first_two (p : ℕ) (d : Label) (hd : coeff d (input p 0) ≠ 0) :
    2*p ≤ d 0 ∧ 5*p ≤ d 0 + d 1 := by
  rw [input_zero] at hd
  have H := (baseline_initial p p).1 d hd
  have ha := H 1 (by decide)
  have hb := H 2 (by decide)
  simp only [prefixSum,Fin.sum_univ_succ,profile_val] at ha hb
  norm_num at ha hb
  omega

end FQHEResearch.JainA05SingleLift
