import FQHEResearch.ChargedCenters

namespace FQHEResearch
open Polynomial

theorem chargedCenterProduct_dvd_of_roots (S : Finset ℂ) (p : ℂ[X])
    (h : ∀ w∈S, p.eval w=0) :
    chargedCenterProduct S ∣ p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simp [chargedCenterProduct]
  | @insert w S hw ih =>
    have hd : X-C w ∣ p := by
      rw [dvd_iff_isRoot]
      exact h w (Finset.mem_insert_self w S)
    obtain ⟨q,hq⟩ := hd
    have hqroots : ∀ z∈S, q.eval z=0 := by
      intro z hz
      have hpz := h z (Finset.mem_insert_of_mem hz)
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at hpz
      exact (mul_eq_zero.mp hpz).resolve_left
        (sub_ne_zero.mpr (fun he=>hw (he ▸ hz)))
    obtain ⟨r,hr⟩ := ih q hqroots
    refine ⟨r,?_⟩
    rw [chargedCenterProduct_insert S w hw,hq,hr,mul_assoc]

theorem chargedCenterProduct_natDegree (S : Finset ℂ) :
    (chargedCenterProduct S).natDegree=S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedCenterProduct]
  | @insert w S hw ih =>
    rw [chargedCenterProduct_insert S w hw,
      natDegree_mul (X_sub_C_ne_zero w) (chargedCenterProduct_ne_zero S),
      natDegree_X_sub_C, ih]
    simp [hw,Nat.add_comm]

/-- The exact degree reduction if p is nonzero, including the original
case h>a where no nonzero component is possible. -/
theorem chargedCenterProduct_division_degree (S : Finset ℂ) (p : ℂ[X])
    (h : ∀ w∈S,p.eval w=0) (hp : p≠0) :
    ∃ Q : ℂ[X], Q≠0 ∧ p=chargedCenterProduct S*Q ∧
       p.natDegree=S.card+Q.natDegree := by
  obtain ⟨Q,hQ⟩ := chargedCenterProduct_dvd_of_roots S p h
  have hQ0 : Q≠0 := by
    intro hz
    exact hp (by rw [hQ,hz,mul_zero])
  refine ⟨Q,hQ0,hQ,?_⟩
  rw [hQ,natDegree_mul (chargedCenterProduct_ne_zero S) hQ0,
    chargedCenterProduct_natDegree]

theorem chargedCenterProduct_division_bound (S : Finset ℂ) (p : ℂ[X]) (a : ℕ)
    (h : ∀ w∈S,p.eval w=0) (hp : p.natDegree<a) (ha : S.card<a) :
    ∃ Q : ℂ[X], p=chargedCenterProduct S*Q ∧ Q.natDegree<a-S.card := by
  by_cases he : p=0
  · refine ⟨0,by simp [he],?_⟩
    simp
    omega
  · obtain ⟨Q,_,hQ,hdeg⟩ := chargedCenterProduct_division_degree S p h he
    refine ⟨Q,hQ,?_⟩
    omega

end FQHEResearch
