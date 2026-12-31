import FQHEResearch.StaticD05Bare

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01
noncomputable section

variable {p M : ℕ} {x : P 4}

def measured (d : ℕ) (f : P 4) : ℝ := ‖tensor d f‖^2

set_option maxHeartbeats 550000 in
theorem bare_term (hp : p = 1 ∨ p = 2) (M : ℕ) (x : P 4) (e : Fin 6) (a : Channel4) :
    weight p M e a * ‖output p M e a (lowest x)‖^2 ≤ (M+1 : ℝ) * size M x := by
  obtain ⟨s,i⟩ := a
  have hn := mul_nonneg (by positivity : (0:ℝ) ≤ M+1) (size_nonneg M x)
  have hz (h : row p e s i (lowest x) = 0) :
      weight p M e (s,i) * ‖output p M e (s,i) (lowest x)‖^2 ≤ (M+1 : ℝ) * size M x := by
    simpa [output,h] using hn
  by_cases hi : i = 0
  · subst i
    by_cases hs : setPair (ends e).1 (ends e).2 s false false = (fun _ => false)
    · have he : level e s = 0 := by simp [level,hs,bars]
      have hg : get e s false false (lowest x) = x := if_pos hs
      have hw : rowWeight p 0 = 1 := rfl
      have h0 : index p e s 0 = shift p := by simp [index,he]
      change planeWeight p / 8 * rowWeight p 0 / ((M+index p e s 0).factorial : ℝ) *
        measured (M+index p e s 0) (row p e s 0 (lowest x)) ≤ _
      rw [(lowest_rows p e s x).1,h0,hw,mul_one]
      rcases hp with rfl|rfl
      · have h : planeWeight 1 = 2 := by norm_num [planeWeight]
        rw [h,show shift 1 = 1 from rfl,hol,if_pos rfl,LinearMap.comp_apply,hg]
        rw [measured,show mid e x = center e x from rfl]
        rw [size,div_mul_eq_mul_div,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) M])
          (pow_le_pow_left₀ (norm_nonneg _) (center_contraction _ _ _) _) (sq_nonneg _)
          (by positivity)
      · have h : planeWeight 2 = 1 := by norm_num [planeWeight]
        rw [h,show shift 2 = 0 from rfl,hol,if_neg (by decide),LinearMap.comp_apply,
          LinearMap.comp_apply,hg]
        rw [Nat.add_zero,measured,show mid e (diff e x) = center e (diff e x) from rfl]
        have hb := (pow_le_pow_left₀ (norm_nonneg _) (center_contraction e M (diff e x)) 2).trans
          (diff_norm e M x)
        rw [size,Nat.factorial_succ]
        push_cast
        have hf := Nat.factorial_pos M
        rw [div_mul_eq_mul_div,← mul_div_assoc,mul_div_mul_left _ _ (by positivity : (M:ℝ)+1 ≠ 0)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hb,sq_nonneg ‖tensor (M+1) x‖]
    · exact hz (bare_absent e s p x hs)
  · exact hz ((lowest_rows p e s x).2 i hi)

theorem bare_bound (hp : p = 1 ∨ p = 2) (M : ℕ) (x : P 4) :
    total p M (lowest x) ≤ 384 * (M+1 : ℝ) * size M x := by
  calc
    _ ≤ ∑ _ : Fin 6, ∑ _ : Channel4, (M+1 : ℝ) * size M x :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => bare_term hp M x e a
    _ = _ := by
      have hc : Fintype.card Channel4 = 64 := by
        simp [Channel4,Pattern,Fintype.card_fun]
      simp [hc]
      ring

end
end FQHEResearch.StaticD05.Four
