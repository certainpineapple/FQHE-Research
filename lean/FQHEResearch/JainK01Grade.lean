import FQHEResearch.JainK01Alternant
import FQHEResearch.JainK01Rows
import FQHEResearch.JainA02OriginalSinglet

/-! Paper II, (II.2) and (B.1). Total pole degree of a determinant
is fixed by the signed shifts, prior to any flux restriction. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainK01Grade
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Alternant
open JainA02PhysicalDelta JainA02RelativeIdeal JainA02OriginalSinglet
open JainA02HighestWeightDegree JainA08Orbit

variable {N p : ℕ}

def grade (p t : ℕ) (a : Index N → Label) : Prop :=
  t + (∑ i, (a i).2.val) = p*(N+1).choose 2 + ∑ i, (a i).1

theorem delta_grade (p : ℕ) (d : Index N →₀ ℕ) (hd : d ∈ (Delta N ^ p).support) :
    ∑ i, d i = p * (N+1).choose 2 := by
  have he := congrArg (coeff d) (Euler_pow _ _ (Euler_Delta N) p)
  rw [globalEuler,vector_euler_coeff,coeff_C_mul] at he
  have h := mul_right_cancel₀ (mem_support_iff.mp hd) he
  unfold subsetDegree at h
  exact_mod_cast h

noncomputable def column (p : ℕ) (a : Index N → Label) : Coeffs N :=
  slater (ordinary ∘ a) (Delta N ^ p)

/-- Explicit labelled matrix entry with every signed assignment.
The finite support sum implements zero extension in (B.1). -/
theorem column_apply (p : ℕ) (a : Index N → Label) (x : Exp N) :
    column p a x = ∑ σ : Perm (Index N), ((Perm.sign σ : ℤ) : ℂ) *
      ∑ d ∈ (Delta N ^ p).support, coeff d (Delta N ^ p) *
        ∏ i, if x i + (a (σ i)).2.val = d i + (a (σ i)).1 then
          fall (a (σ i)).2 (d i) else 0 := by
  rw [column,slater,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,character,show 2-1 = 1 from rfl,pow_one,
    Function.comp_apply,apply_sum,ordinary]

theorem slater_grade (p : ℕ) (a : Index N → Label) (R : Index N → Row)
    (hR : ∀ i b x, R i b x ≠ 0 → x + (a i).2.val = b + (a i).1)
    (x : Exp N) (h : slater R (Delta N ^ p) x ≠ 0) : grade p (∑ i, x i) a := by
  rw [slater,Finset.sum_apply] at h
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Pi.smul_apply,smul_eq_mul,apply_sum] at hσ
  obtain ⟨d,hd,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hσ)
  have hx (i) := hR (σ i) (d i) (x i)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hc) i (Finset.mem_univ i))
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hx i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i => (a i).2.val),Equiv.sum_comp σ (fun i => (a i).1),
    delta_grade p d hd] at he
  exact he

theorem column_grade (a : Index N → Label) (x : Exp N) (h : column p a x ≠ 0) :
    grade p (∑ i, x i) a := by
  apply slater_grade p a (ordinary ∘ a) _ x h
  intro i b y hy
  exact of_not_not fun h' => hy (if_neg h')

theorem column_inj (a : Index N → Label) (h : column p a ≠ 0) : Function.Injective a := by
  intro i j he
  by_contra hn
  exact h (duplicate_zero _ _ hn (congrArg ordinary he))

end FQHEResearch.JainK01Grade
