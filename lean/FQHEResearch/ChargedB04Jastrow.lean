import FQHEResearch.ChargedB04Alternating

namespace FQHEResearch.SingleQP
open MvPolynomial

open JainA02RelativeIdeal JainA02PhysicalSU2

variable {q : ℕ}

private theorem vector_product {I : Type*} (a : ℕ) (S : Finset I)
    (H U : I→Poly q) (h : ∀ i,vectorField Finset.univ a (H i)=U i*H i) :
    vectorField Finset.univ a (∏ i∈S,H i) = (∑ i∈S,U i)*(∏ i∈S,H i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,zero_mul]
    simpa using vector_C (N:=q) Finset.univ a 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,vector_mul,h,ih]
    ring

private theorem vector_power (a p : ℕ) (H U : Poly q)
    (h : vectorField Finset.univ a H=U*H) :
    vectorField Finset.univ a (H^p)=C (p:ℂ)*U*H^p := by
  induction p with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,map_zero,zero_mul]
    simpa using vector_C (N:=q) Finset.univ a 1
  | succ p ih =>
    rw [pow_succ,vector_mul,ih,h,Nat.cast_succ,map_add,map_one]
    ring

/-- An electron occurs in exactly q differences, including those
in which it is the right-hand endpoint. -/
theorem sum_endpoints (q : ℕ) :
    (∑ e ∈ (Finset.univ : Finset (Fin (q+1) × Fin (q+1))).filter (fun e=>e.1<e.2),
      (X e.1 + X e.2 : Poly q)) = C (q:ℂ)*(∑ i : Fin (q+1), X i) := by
  classical
  rw [Finset.sum_add_distrib,Finset.sum_filter,Finset.sum_filter,Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ j : Fin (q+1), if j≠i then (X i : Poly q) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h|h|h
      · simp [h,not_lt.mpr h.le,Ne.symm h.ne]
      · simp [h]
      · simp [h,not_lt.mpr h.le,h.ne]
    _ = _ := by
      rw [←Finset.sum_filter]
      have he : Finset.univ.filter (fun j : Fin (q+1)=>j≠i)=Finset.univ.erase i := by
        ext j
        simp
      rw [he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
        Fintype.card_fin,Nat.succ_sub_one,nsmul_eq_mul,map_natCast]

/-- The actual Jastrow polynomial is annihilated by both global
rotation generators at its own flux. This uses an arbitrary number
of electrons, in particular 2n+1. -/
theorem jastrow_singlet (a : Axis) (s q : ℕ) :
    electron a (s*q) ((chargedVandermonde : Poly q)^s) = 0 := by
  let S := (Finset.univ : Finset (Fin (q+1) × Fin (q+1))).filter (fun e=>e.1<e.2)
  let H := fun e : Fin (q+1) × Fin (q+1)=>chargedDifference e.1 e.2
  cases a with
  | up =>
    rw [electron_up]
    change vectorField Finset.univ 0 ((∏ e∈S,H e)^s)=0
    have h (e : Fin (q+1) × Fin (q+1)) : vectorField Finset.univ 0 (H e) = (0 : Poly q)*H e := by
      rw [show H e=JainA02RelativeIdeal.diff e.1 e.2 by rfl,vector_diff _ _ _ _
        (Finset.mem_univ _) (Finset.mem_univ _),pow_zero,pow_zero,sub_self,zero_mul]
    have he := vector_product 0 S H (fun _=>0) h
    rw [vector_power 0 s _ _ he]
    simp
  | down =>
    rw [electron_down]
    change C ((s*q:ℕ):ℂ)*(∑ i : Fin (q+1),X i)*(∏ e∈S,H e)^s-
      vectorField Finset.univ 2 ((∏ e∈S,H e)^s)=0
    let U := fun e : Fin (q+1) × Fin (q+1)=>(X e.1+X e.2 : Poly q)
    have h (e : Fin (q+1) × Fin (q+1)) : vectorField Finset.univ 2 (H e) = U e*H e := by
      rw [show H e=JainA02RelativeIdeal.diff e.1 e.2 by rfl,vector_diff _ _ _ _
        (Finset.mem_univ _) (Finset.mem_univ _)]
      unfold U JainA02RelativeIdeal.diff
      ring
    have he := vector_product 2 S H U h
    have hu : ∑ e∈S,U e=C (q:ℂ)*(∑ i : Fin (q+1),X i) := sum_endpoints q
    rw [vector_power 2 s _ _ he,hu,Nat.cast_mul,map_mul]
    ring

end FQHEResearch.SingleQP
