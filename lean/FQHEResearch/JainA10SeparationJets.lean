import FQHEResearch.JainA10SeparationPowers

/-! Paper I, (A.11)–(A.12). Instead of forming the confluent matrix,
test the dual functional at each pole and eliminate the jets in
descending order. This uses exactly the same degree budget. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {q d r a : ℕ} {L : ℂ[X] →ₗ[ℂ] ℂ}

def nodes (w : Fin (q+1) → ℂ) (r : ℕ) : ℂ[X] :=
  ∏ i, (X - C (w i))^r

theorem degree_nodes (w : Fin (q+1) → ℂ) (r : ℕ) :
    (nodes w r).natDegree ≤ (q+1)*r := by
  unfold nodes
  apply (natDegree_prod_le _ _).trans
  simp [natDegree_pow, natDegree_X_sub_C]

def pole (x : ℂ) := -x⁻¹

theorem pole_eq {x : ℂ} (hx : x ≠ 0) :
    1+C (pole x)*X = C (pole x)*(X-C x) := by
  rw [mul_sub, ← map_mul, pole, neg_mul, inv_mul_cancel₀ hx, map_neg, map_neg, map_one]
  ring

theorem pole_test {x : ℂ} (hx : x ≠ 0)
    (h : X^a ∣ pencil L d (1+C (pole x)*X) X)
    {i : ℕ} (hi : i ≤ d) (hj : d-i < a) :
    L ((X-C x)^i * X^(d-i)) = 0 := by
  obtain ⟨b,hb⟩ := h
  have hc := congrArg (fun p : ℂ[X] => p.coeff (d-i)) hb
  simp only [coeff_pencil _ _ _ (Nat.sub_le d i), coeff_X_pow_mul', if_neg (not_le.mpr hj),
    Nat.sub_sub_self hi] at hc
  have hz := (mul_eq_zero.mp hc).resolve_left (choose_ne (Nat.sub_le d i))
  rw [pole_eq hx, mul_pow, mul_assoc, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by simp [pole,hx]))

/-- The order at pole h forces all surviving functionals to be
supported on the r jets at h. Other nodes need not be ordered. -/
theorem one_node {w : Fin (q+1) → ℂ} (hw : Function.Injective w)
    (hd : (q+1)*r ≤ d)
    (hg : ∀ p : ℂ[X], p.natDegree ≤ d-(q+1)*r → L (nodes w r * p) = 0)
    (h : Fin (q+1)) (hn : w h ≠ 0)
    (hp : X^(q*r) ∣ pencil L d (1+C (pole (w h))*X) X) :
    ∀ g : ℂ[X], g.natDegree ≤ d-r → L ((X-C (w h))^r*g) = 0 := by
  rw [Nat.succ_mul] at hd
  apply eliminate_from (by omega)
  intro i hi hid
  by_cases hsmall : d-i < q*r
  · refine ⟨X^(d-i), by rw [natDegree_X_pow], ?_, pole_test hn hp hid hsmall⟩
    rw [eval_pow, eval_X]
    exact pow_ne_zero _ hn
  let S := Finset.univ.erase h
  let P := ∏ j ∈ S, (X-C (w j))^r
  refine ⟨P, ?_, ?_, ?_⟩
  · apply (natDegree_prod_le S _).trans
    simp [natDegree_pow,natDegree_X_sub_C,S,Finset.card_erase_of_mem]
    omega
  · unfold P
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1 (hw e.symm)))
  · have he : nodes w r = (X-C (w h))^r * P :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ h)).symm
    have hk := hg ((X-C (w h))^(i-r)) (by
      rw [natDegree_pow, natDegree_X_sub_C, mul_one, Nat.succ_mul]
      omega)
    rw [he, mul_right_comm, ← pow_add, Nat.add_sub_of_le hi] at hk
    exact hk

theorem separate_nodes {w : Fin (q+1) → ℂ} (hq : 1 ≤ q) (hw : Function.Injective w)
    (hn : ∀ i, w i ≠ 0) (hd : (q+1)*r ≤ d)
    (hg : ∀ p : ℂ[X], p.natDegree ≤ d-(q+1)*r → L (nodes w r * p) = 0)
    (hp : ∀ h, X^(q*r) ∣ pencil L d (1+C (pole (w h))*X) X) :
    ∀ g : ℂ[X], g.natDegree ≤ d → L g = 0 := by
  have h := fun i => one_node hw hd hg i (hn i) (hp i)
  let j : Fin (q+1) := ⟨1, by omega⟩
  have h0 : (0 : Fin (q+1)) ≠ j := by simp [j, Fin.ext_iff]
  exact eliminate_two (hw.ne h0) ((Nat.mul_le_mul_right r (by omega : 2 ≤ q+1)).trans hd)
    (h 0) (h j)

end
end FQHEResearch.JainA10Separation
