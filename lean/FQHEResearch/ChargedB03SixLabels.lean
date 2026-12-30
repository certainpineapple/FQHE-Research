import FQHEResearch.JainA08GraphRootDelta
import FQHEResearch.JainA01LocalRieszDirection

/-! B.19–20. The four ordered six-particle coefficients are at
most one step above the third and fifth prefix minima. Here m=p−1. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainA08Graph JainA08Squeeze
open JainA01LocalRieszDirection JainPhysicalCalibration JainSixDirectionPolynomials

abbrev Exp := Fin 6 →₀ ℕ

noncomputable def lab (m a b : ℕ) : Exp :=
  exp6 ![0,m,2*m+2+a,3*m+4-a,4*m+5+b,5*m+7-b]

noncomputable def step (a b : ℕ) : Exp := exp6 ![0,1,2+a,3-a,4+b,5-b]

theorem label_eq (m : ℕ) (a b : Bool) : label16 (m+1) a b = lab m (bit a) (bit b) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change 2*(m+1)+bit a = 2*m+2+bit a
    omega
  · change 3*(m+1)+1-bit a = 3*m+4-bit a
    omega
  · change 4*(m+1)+1+bit b = 4*m+5+bit b
    omega
  · change 5*(m+1)+2-bit b = 5*m+7-bit b
    omega

theorem step_swap {i j : Fin 6} (hij : i ≠ j) (d : Exp) :
    coeff (Finsupp.mapDomain (Equiv.swap i j) d) (Delta 5) = -coeff d (Delta 5) := by
  have he := coeff_rename_mapDomain _ (Equiv.swap i j).injective (Delta 5) d
  rw [Delta_rename,Equiv.Perm.sign_swap hij] at he
  simpa using congrArg Neg.neg he

theorem step_coeff {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    coeff (step a b) (Delta 5) = (-1:ℂ)^a * (-1:ℂ)^b := by
  have h0 : step 0 0 = stair 6 := by
    ext i
    fin_cases i <;> simp [step,exp6_apply,stair] <;> rfl
  have h1 : step 1 0 = Finsupp.mapDomain (Equiv.swap 2 3) (step 0 0) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply,Equiv.symm_swap]
    fin_cases i <;> simp [step,exp6_apply,Equiv.swap_apply_def]
  have h2 (t) : step t 1 = Finsupp.mapDomain (Equiv.swap 4 5) (step t 0) := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply,Equiv.symm_swap]
    fin_cases i <;> simp [step,exp6_apply,Equiv.swap_apply_def]
  interval_cases a <;> interval_cases b <;>
    simp only [h2,step_swap (show (4:Fin 6) ≠ 5 by decide),h1,
      step_swap (show (2:Fin 6) ≠ 3 by decide),h0,(delta_stair 5).2] <;> norm_num

/-- Prefix minima through the total, before and after multiplying
by an additional Vandermonde. -/
def Bounds (m b : ℕ) (d : Exp) : Prop :=
  m ≤ d 0 + d 1 ∧ 3*m + 2*b ≤ d 0 + d 1 + d 2 ∧
  6*m + 6*b ≤ d 0 + d 1 + d 2 + d 3 ∧
  10*m + 11*b ≤ d 0 + d 1 + d 2 + d 3 + d 4 ∧
  15*m + 18*b ≤ d 0 + d 1 + d 2 + d 3 + d 4 + d 5

def Ordered (m b : ℕ) (F : P 5) : Prop := ∀ d, coeff d F ≠ 0 → Bounds m b d

theorem delta_ordered : Ordered 1 0 (Delta 5) := by
  intro d hd
  have hl := (delta_stair 5).1 d hd
  have h2 := hl 2 (by decide)
  have h3 := hl 3 (by decide)
  have h4 := hl 4 (by decide)
  have h5 := hl 5 (by decide)
  have h6 := hl 6 (by decide)
  have he (u : Fin 6 → ℕ) (x : ℕ) : prefixSum u x =
      (if 0 < x then u 0 else 0) + ((if 1 < x then u 1 else 0) +
      ((if 2 < x then u 2 else 0) + ((if 3 < x then u 3 else 0) +
      ((if 4 < x then u 4 else 0) + (if 5 < x then u 5 else 0))))) := by
    unfold prefixSum
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  norm_num [he,stair,show (3:Fin 6).val = 3 from rfl,show (4:Fin 6).val = 4 from rfl,
    show (5:Fin 6).val = 5 from rfl] at h2 h3 h4 h5 h6
  unfold Bounds
  omega

theorem ordered_next {m : ℕ} {F : P 5} (hf : Ordered m 1 F) :
    Ordered (m+1) 1 (Delta 5 * F) := by
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr hd))
  have h1 := delta_ordered a (mem_support_iff.mp ha)
  have h2 := hf b (mem_support_iff.mp hb)
  simp only [Bounds,Finsupp.add_apply] at h1 h2 ⊢
  omega

end FQHEResearch.SingleHole.Six
