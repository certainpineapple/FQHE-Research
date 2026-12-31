import FQHEResearch.StaticD06Matching

/-! All contact channels of (D.2), before projecting the four particles
to a statistics character. Here q−2 is the physical pair degree.
The scaled relative coordinate is z₂−z₁ = 2ξ. The four outputs are
the leading jet, the single relative bar, the double occupation and
the single center excitation. The double occupation has two mutually
orthogonal outputs, with squared weights 1/2 and 1. -/

namespace FQHEResearch.StaticD06
noncomputable section

abbrev Channel := Fin 4
abbrev Spinor := Spin → ℂ

def transform {V : Type*} [AddCommGroup V] [Module ℂ V]
    (q : ℕ) (x : Spin → V) : Channel → V :=
  let r := x (false,true) - x (true,false)
  ![x (false,false) - ((q:ℂ)-1) • r - (((q:ℂ)-1)*q) • x (true,true),
    r + (2*(q:ℂ)) • x (true,true), x (true,true), x (false,true) + x (true,false)]

theorem transform_map {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (L : U →ₗ[ℂ] V) (q : ℕ) (x : Spin → U) (i : Channel) :
    L (transform q x i) = transform q (fun b => L (x b)) i := by
  fin_cases i <;> simp [transform]

def jetFactor (p q : ℕ) : Channel → ℝ :=
  let good := q%2 = (p-1)%2
  ![if good ∧ 2 ≤ q ∧ q < p+2 then 4^(q-2) else 0,
    if good ∧ 1 ≤ q ∧ q < p then 4^(q-1) else 0,
    (if good ∧ q < p then 4^q/2 else 0) + (if good ∧ q+2 < p then 4^q else 0),
    if ¬ good ∧ 1 ≤ q ∧ q < p+1 then 4^(q-1)/2 else 0]

theorem jetFactor_nonneg (p q : ℕ) (r : Channel) : 0 ≤ jetFactor p q r := by
  fin_cases r <;> simp [jetFactor] <;> split_ifs <;> positivity

def spinEnergy (p q : ℕ) (x : Spinor) :=
  ∑ r, scale p * jetFactor p q r * ‖transform q x r‖^2

theorem spinEnergy_nonneg (p q : ℕ) (x : Spinor) : 0 ≤ spinEnergy p q x :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (scale_pos p).le (jetFactor_nonneg _ _ _)) (sq_nonneg _)

theorem spinEnergy_zero (p q : ℕ) : spinEnergy p q 0 = 0 := by
  have h (r : Channel) : transform q (0 : Spinor) r = 0 := by
    fin_cases r <;> simp [transform]
  simp [spinEnergy,h]

theorem spinEnergy_scale (p q : ℕ) (a : ℂ) (x : Spinor) :
    spinEnergy p q (a • x) = ‖a‖^2 * spinEnergy p q x := by
  have h (r : Channel) : transform q (a • x) r = a * transform q x r := by
    simpa only [LinearMap.mulLeft_apply,Pi.smul_def,smul_eq_mul] using
      (transform_map (LinearMap.mulLeft ℂ a) q x r).symm
  rw [spinEnergy,spinEnergy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [h,norm_mul,mul_pow]
  ring

theorem spinEnergy_cutoff {p q : ℕ} (h : p+2 ≤ q) (x : Spinor) :
    spinEnergy p q x = 0 := by
  have hz (r : Channel) : jetFactor p q r = 0 := by
    fin_cases r <;> simp [jetFactor] <;> first | omega | (split_ifs <;> first | omega | norm_num)
  simp [spinEnergy,hz]

end
end FQHEResearch.StaticD06
