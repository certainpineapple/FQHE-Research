import FQHEResearch.ChargedB04Jastrow
import FQHEResearch.ChargedB05Ordinary

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows MvPolynomial JainA02PhysicalSU2 JainA05RowSweep

variable {q : ℕ}

private theorem vector_product {I : Type*} (a : ℕ) (S : Finset I)
    (H U : I→P q) (h : ∀ i,vectorField Finset.univ a (H i)=U i*H i) :
    vectorField Finset.univ a (∏ i∈S,H i) = (∑ i∈S,U i)*(∏ i∈S,H i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty,zero_mul]
    simpa using vector_C (N:=q) Finset.univ a 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,vector_mul,h,ih]
    ring

private theorem vector_power (a p : ℕ) (H U : P q)
    (h : vectorField Finset.univ a H=U*H) :
    vectorField Finset.univ a (H^p)=C (p:ℂ)*U*H^p := by
  induction p with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,map_zero,zero_mul]
    simpa using vector_C (N:=q) Finset.univ a 1
  | succ p ih =>
    rw [pow_succ,vector_mul,ih,h,Nat.cast_succ,map_add,map_one]
    ring


noncomputable def S (D : ℕ) : Row :=
  (Polynomial.C (D : ℂ) * Polynomial.X^2,-Polynomial.X^3)

private abbrev edges (q : ℕ) :=
  (Finset.univ : Finset (Fin (q+1) × Fin (q+1))).filter (fun e=>e.1<e.2)

private theorem squares (q : ℕ) :
    (∑ e ∈ edges q, ((X e.1)^2 + (X e.2)^2 : P q)) =
      C (q:ℂ)*(∑ i : Fin (q+1), (X i)^2) := by
  have h := congrArg (aeval (fun i : Fin (q+1) => (X i : P q)^2))
    (SingleQP.sum_endpoints q)
  simpa [edges] using h

private theorem cross (q : ℕ) :
    (∑ i : Fin (q+1),∑ j, if i=j then 0 else (X i * X j : P q)) =
      2 * (∑ e ∈ edges q, X e.1 * X e.2) := by
  rw [two_mul,edges,Finset.sum_filter,Fintype.sum_prod_type]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h]
  · simp [h,Ne.symm h.ne,not_lt.mpr h.le,mul_comm]

/-- B.13, with the off-diagonal electron pairs counted in both orders. -/
theorem S_jastrow (q p : ℕ) :
    let H := (chargedVandermonde : P q)^p
    (∑ i,localRow (S (p*q)) i H) +
      (p/2 : ℂ) • (∑ i : Fin (q+1),∑ j, if i=j then 0 else X i * X j * H) = 0 := by
  let H := fun e : Fin (q+1) × Fin (q+1)=>chargedDifference e.1 e.2
  let U := fun e : Fin (q+1) × Fin (q+1)=>((X e.1)^2+(X e.2)^2+X e.1*X e.2 : P q)
  have h (e : Fin (q+1) × Fin (q+1)) : vectorField Finset.univ 3 (H e) = U e*H e := by
    rw [show H e=JainA02RelativeIdeal.diff e.1 e.2 by rfl,vector_diff _ _ _ _
      (Finset.mem_univ _) (Finset.mem_univ _)]
    unfold U JainA02RelativeIdeal.diff
    ring
  have he := vector_product 3 (edges q) H U h
  have hu : ∑ e∈edges q,U e=C (q:ℂ)*(∑ i : Fin (q+1),(X i)^2)+
      ∑ e∈edges q,X e.1*X e.2 := by
    unfold U
    rw [Finset.sum_add_distrib,squares]
  have hv := vector_power 3 p _ _ he
  rw [hu] at hv
  let J := (chargedVandermonde : P q)^p
  have hS (i : Fin (q+1)) : localRow (S (p*q)) i J =
      C ((p*q:ℕ):ℂ) * X i^2 * J - (X i)^3 * chargedPartial i J := by
    simp [S,localRow_apply,chargedRowAt,chargedLiftRow,sub_eq_add_neg]
  change (∑ i,localRow (S (p*q)) i J) +
      (p/2 : ℂ) • (∑ i : Fin (q+1),∑ j, if i=j then 0 else X i * X j * J) = 0
  have hc : (∑ i : Fin (q+1),∑ j, if i=j then 0 else X i * X j * J) =
      2 * (∑ e ∈ edges q, X e.1 * X e.2) * J := by
    rw [←cross]
    simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [hc]
  simp only [hS,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum]
  change vectorField Finset.univ 3 J = C (p:ℂ) * _ * J at hv
  rw [←vectorField,hv,smul_eq_C_mul,Nat.cast_mul,map_mul]
  have h2 : C ((p:ℂ)/2) * (2 : P q) = C (p:ℂ) := by
    rw [← map_ofNat (C : ℂ →+* P q) 2,← map_mul,div_mul_cancel₀ _ (by norm_num)]
  linear_combination ((∑ e∈edges q, X e.1*X e.2) * J) * h2

end FQHEResearch.Exciton
