import FQHEResearch.LaughlinE05PairKernel

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def tupleExp (f : Fin a → Fin (L+1)) : Expo a :=
  Finsupp.equivFunOnFinite.symm (fun i => (f i).val)

@[simp] theorem tupleExp_apply (f : Fin a → Fin (L+1)) (i : Fin a) :
    tupleExp f i = (f i).val := rfl

theorem tupleExp_inj {f g : Fin a → Fin (L+1)} (h : tupleExp f = tupleExp g) : f = g := by
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

theorem tupleExp_fits (f : Fin a → Fin (L+1)) : Fits L (tupleExp f) :=
  fun i => Nat.le_of_lt_succ (f i).isLt

def boxEval (x : State a L) : P a →ₗ[ℝ] ℝ :=
  ∑ f : Fin a → Fin (L+1), x.val (monomial (tupleExp f) 1) • lcoeff ℝ (tupleExp f)

theorem boxEval_monomial (x : State a L) (d : Expo a) (c : ℝ) :
    boxEval x (monomial d c) = x.val (monomial d c) := by
  classical
  simp only [boxEval,LinearMap.sum_apply,LinearMap.smul_apply,lcoeff_apply,
    coeff_monomial,smul_eq_mul]
  by_cases hd : Fits L d
  · let f : Fin a → Fin (L+1) := fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
    have hf : tupleExp f = d := by ext i; rfl
    rw [sum_eq_single f]
    · rw [hf,if_pos rfl]
      rw [show monomial d c = c • monomial d 1 by rw [smul_monomial,smul_eq_mul,mul_one],
        map_smul,smul_eq_mul]
      ring
    · intro b _ hb
      rw [if_neg (by intro he; exact hb (tupleExp_inj (he.symm.trans hf.symm))),mul_zero]
    · simp
  · have hz : x.val (monomial d c) = 0 := by
      apply x.property.2
      intro e he
      rw [coeff_monomial,if_neg]
      rintro rfl
      exact hd he
    rw [hz]
    apply sum_eq_zero
    intro f _
    rw [if_neg (by intro he; exact hd (he ▸ tupleExp_fits f)),mul_zero]

theorem boxEval_apply (x : State a L) (p : P a) :
    x.val p = ∑ f : Fin a → Fin (L+1), coeff (tupleExp f) p *
      x.val (monomial (tupleExp f) 1) := by
  classical
  have he : boxEval x = x.val := by
    apply LinearMap.ext
    intro q
    rw [as_sum q,map_sum,map_sum]
    apply sum_congr rfl
    intro d _
    exact boxEval_monomial x d _
  calc
    x.val p = boxEval x p := congrArg (fun f : P a →ₗ[ℝ] ℝ => f p) he.symm
    _ = _ := by
      simp only [boxEval,LinearMap.sum_apply,LinearMap.smul_apply,lcoeff_apply,smul_eq_mul]
      apply sum_congr rfl
      intro f _
      ring

end
end FQHEResearch.LaughlinE05

