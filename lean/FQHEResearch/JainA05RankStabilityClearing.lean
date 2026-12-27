import FQHEResearch.ChargedB01PowerLiteralMap

/-! Paper I, §11. The cleared row basis in B01's literal A+B∂
coordinates. The parameter a is n+ps+L. Slot d₀ is a spare
boundary slot, never reached with |μ|≤D and L=D+1. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior

variable {a : ℕ}

/-- The derivative row after clearing is d_j − L e_{j−1}.
At j=0 we complete the basis with the ordinary derivative. -/
noncomputable def shiftedD (L j : ℕ) : ℂ[X] × ℂ[X] :=
  (if 0 < j then C ((j : ℂ) - L) * X^(j-1) else 0, X^j)

noncomputable def clearedPair (p q L : ℕ) (i : Fin (2*a)) : ℂ[X] × ℂ[X] :=
  if i.val+1 < a then (X^i.val, 0)
  else if i.val+1 = 2*a then (C ((p*q : ℕ) : ℂ) * X^(a-1), -X^a)
  else shiftedD L (i.val+1-a)

theorem clearedPair_mem (p q L : ℕ) (ha : 2 ≤ a) (i : Fin (2*a)) :
    clearedPair p q L i ∈ chargedPowerLiteralE p (a-2) q := by
  change chargedCoeffBound (a-2+2) (clearedPair p q L i).1 ∧
    chargedCoeffBound (a-2+3) (clearedPair p q L i).2 ∧
    (clearedPair p q L i).1.coeff (a-2+1) =
      -((p*q : ℕ) : ℂ) * (clearedPair p q L i).2.coeff (a-2+2)
  rw [show a-2+2=a by omega, show a-2+3=a+1 by omega, show a-2+1=a-1 by omega]
  unfold clearedPair
  split_ifs <;> refine ⟨?_,?_,?_⟩
  all_goals
    try intro k hk
  all_goals
    simp only [shiftedD, coeff_C_mul, coeff_X_pow, coeff_neg, coeff_zero] <;>
      try split_ifs
  all_goals try simp only [coeff_C_mul, coeff_X_pow, coeff_zero]
  all_goals try split_ifs
  all_goals first | omega | ring

noncomputable def clearedRow (p q L : ℕ) (ha : 2 ≤ a) (i : Fin (2*a)) :
    chargedPowerLiteralE p (a-2) q :=
  ⟨clearedPair p q L i, clearedPair_mem p q L ha i⟩

/-- Read e_i by subtracting the known d_{i+1} contribution. -/
noncomputable def rowDual (L : ℕ) (i : Fin (2*a)) : (ℂ[X] × ℂ[X]) →ₗ[ℂ] ℂ where
  toFun v :=
    if i.val+1 < a then v.1.coeff i.val - (((i.val+1 : ℕ) : ℂ) - L) * v.2.coeff (i.val+1)
    else if i.val+1 = 2*a then -v.2.coeff a
    else v.2.coeff (i.val+1-a)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, coeff_add]; split_ifs <;> ring
  map_smul' z v := by
    simp only [Prod.smul_fst, Prod.smul_snd, coeff_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem rowDual_apply (p q L : ℕ) (ha : 2 ≤ a) (i j : Fin (2*a)) :
    rowDual L i (clearedPair p q L j) = if j = i then 1 else 0 := by
  simp only [rowDual, LinearMap.coe_mk, AddHom.coe_mk, clearedPair, Fin.ext_iff]
  split_ifs <;> try omega
  all_goals
    simp only [shiftedD, coeff_C_mul, coeff_X_pow, coeff_neg, coeff_zero] <;>
      try split_ifs
  all_goals try simp only [coeff_C_mul, coeff_X_pow, coeff_zero]
  all_goals try split_ifs
  all_goals try omega
  all_goals try ring1
  all_goals
    have he : j.val+1-a = i.val+1 := by omega
    rw [he]
    ring

end FQHEResearch.JainA05RankStability.Exterior
