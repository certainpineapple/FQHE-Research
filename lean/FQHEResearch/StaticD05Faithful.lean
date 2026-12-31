import FQHEResearch.StaticD05Fock

/-! The Fischer form is nondegenerate on the relative component.
We give the Euler identity directly on products of differences. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {d : ℕ} {f : P 4}

theorem derivative_grade (hf : Relative 4 d f) (i : Fin 4) :
    Relative 4 (d-1) (pderiv i f) ∧ (d = 0 → pderiv i f = 0) := by
  induction hf with
  | const => rw [pderiv_C]; exact ⟨.zero _,fun _ => rfl⟩
  | zero => rw [map_zero]; exact ⟨.zero _,fun _ => rfl⟩
  | add _ _ h k =>
    rw [map_add]
    exact ⟨h.1.add k.1,fun he => by rw [h.2 he,k.2 he,add_zero]⟩
  | @step m g a b hg h =>
    refine ⟨?_,by omega⟩
    rw [pderiv_mul,map_sub,sub_mul,Nat.add_sub_cancel]
    have hx (j) : Relative 4 m (pderiv i (X j) * g) := by
      rw [pderiv_X,Pi.single_apply]
      split_ifs
      · rw [one_mul]; exact hg
      · rw [zero_mul]; exact .zero _
    apply ((hx b).sub (hx a)).add
    by_cases he : m = 0
    · rw [h.2 he,mul_zero]; exact .zero _
    simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using h.1.step a b

theorem relative_euler (hf : Relative 4 d f) :
    ∑ i : Fin 4, X i * pderiv i f = (d : ℂ) • f := by
  induction hf with
  | const => simp
  | zero => simp
  | add _ _ h k => simp only [map_add,mul_add,Finset.sum_add_distrib,h,k,smul_add]
  | @step m g a b _ h =>
    have he (j) : ∑ i : Fin 4, (X i * pderiv i (X j) : P 4) = X j := by
      simp [pderiv_X,Pi.single_apply]
    calc
      _ = ∑ i, ((X i * pderiv i (X b) - X i * pderiv i (X a))*g +
          (X b-X a)*(X i * pderiv i g)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_mul,map_sub]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,
          he,he,← Finset.mul_sum,h,← C_mul',← C_mul',Nat.cast_add,Nat.cast_one,map_add,map_one]
        ring

theorem tensor_faithful (hf : Relative 4 d f) (h : tensor d f = 0) : f = 0 := by
  induction d generalizing f with
  | zero =>
    have hz : coeff 0 f = 0 := congrArg (fun y : ArraySpace 0 => y Fin.elim0) h
    exact (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hf.grade.totalDegree_le)).trans
      (by rw [hz,map_zero])
  | succ d ih =>
    have hd (i : Fin 4) : pderiv i f = 0 := by
      apply ih (derivative_grade hf i).1
      ext w
      rw [tensor_apply,← tensor_cons,← tensor_apply,h]
      rfl
    have he := relative_euler hf
    simp only [hd,mul_zero,Finset.sum_const_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

end
end FQHEResearch.StaticD05.Four
