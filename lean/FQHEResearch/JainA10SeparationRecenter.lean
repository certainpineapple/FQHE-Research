import FQHEResearch.JainA10SeparationExpansion

/-! The triangular change of basis at ξ = s + η preceding (A.12).
For nonpolar nodes it suffices to show containment of the translated
columns, because translation of the whole polynomial is injective. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {d r a : ℕ} {x s : ℂ} {g : ℂ[X]}

def jetSpace (d r : ℕ) (x : ℂ) : Submodule ℂ ℂ[X] :=
  Submodule.span ℂ (Set.range (fun j : Fin r => jetColumn d j.val x))

theorem jetSpace_iff :
    g ∈ jetSpace d r x ↔
      ∃ b : Fin r → ℂ, g = ∑ j, C (b j) * jetColumn d j.val x := by
  rw [jetSpace,Submodule.mem_span_range_iff_exists_fun]
  simp only [smul_eq_C_mul, eq_comm (a:=g)]

theorem shift_injective (s : ℂ) :
    Function.Injective (fun g : ℂ[X] => g.comp (C s+X)) := by
  intro p q h
  have he := congrArg (fun f : ℂ[X] => f.comp (X-C s)) h
  simp only [comp_assoc,add_comp,X_comp,C_comp,show C s+(X-C s)=X by ring,comp_X] at he
  exact he

private theorem shift_column (hs : 1+s*x ≠ 0) (hr : r ≤ d) (j : Fin r) :
    (jetColumn d j.val x).comp (C s+X) ∈ jetSpace d r (chart s x) := by
  let y := chart s x
  let U := (1+C y*X : ℂ[X])
  have h₁ : C s+X = C (1-s*y)*X+C s*U := by
    unfold U
    rw [map_sub,map_one,map_mul]
    ring
  have h₂ : 1+C x*(C s+X) = C (1+s*x)*U := by
    have h : (1+s*x)*y = x := mul_div_cancel₀ _ hs
    unfold U
    rw [mul_add (C (1+s*x)),mul_one,← mul_assoc (C (1+s*x)),← map_mul,h,
      map_add,map_one,map_mul]
    ring
  rw [jetColumn,mul_comp,pow_comp,X_comp,pow_comp,add_comp,one_comp,mul_comp,C_comp,
    X_comp,h₂,h₁,add_pow,Finset.sum_mul]
  apply Submodule.sum_mem
  intro k hk
  have hj : k ≤ j.val := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  let b := (1-s*y)^k * s^(j.val-k) * (j.val.choose k : ℂ) * (1+s*x)^(d-j.val)
  have hm : jetColumn d k y ∈ jetSpace d r y :=
    Submodule.subset_span ⟨⟨k,by omega⟩,rfl⟩
  convert (jetSpace d r y).smul_mem b hm using 1
  rw [smul_eq_C_mul, jetColumn, show d-k = (j.val-k)+(d-j.val) by omega]
  unfold b U
  simp only [map_mul,map_pow,map_natCast,mul_pow,pow_add]
  ring

theorem shift_space (hs : 1+s*x ≠ 0) (hr : r ≤ d) (hg : g ∈ jetSpace d r x) :
    g.comp (C s+X) ∈ jetSpace d r (chart s x) := by
  obtain ⟨b,rfl⟩ := jetSpace_iff.mp hg
  rw [sum_comp]
  apply Submodule.sum_mem
  intro j _
  rw [mul_comp,C_comp,← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (shift_column hs hr j)

theorem shift_polar (hx : x ≠ 0) (ha : a+r ≤ d) (hg : g ∈ jetSpace d r x) :
    X^a ∣ g.comp (C (pole x)+X) := by
  obtain ⟨b,rfl⟩ := jetSpace_iff.mp hg
  rw [sum_comp]
  apply Finset.dvd_sum
  intro j _
  have he : 1+C x*(C (pole x)+X) = X*C x := by
    rw [mul_add,← map_mul,pole,mul_neg,mul_inv_cancel₀ hx,map_neg,map_one]
    ring
  rw [mul_comp,jetColumn,mul_comp,pow_comp (1+_),add_comp,one_comp,mul_comp,C_comp,
    C_comp,X_comp,he,mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _) _

end
end FQHEResearch.JainA10Separation
