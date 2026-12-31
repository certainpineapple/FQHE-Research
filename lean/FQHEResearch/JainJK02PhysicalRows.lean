import FQHEResearch.JainA02ActualSingletRows

open MvPolynomial
namespace FQHEResearch.JainJK02PhysicalRows
open JainA02GlobalRaise JainA02RelativeIdeal JainA02ActualSingletRows
open JainA02OperatorDeterminant JainOrderedParticle

variable {N : ℕ}

/-- Adjacent true unshifted rows are the manuscript U_j,V_{j+1}.
The sum is exactly C_q times the ordinary multiplication row. -/
theorem unshifted_adjacent_sum (i : Fin (N+1)) (M : ℂ) (j : ℕ) (F : P N) :
    rowA i M j F+rowB i (j+1) F=C (M+2)*(X i)^j*F := by
  have hB : rowB i (j+1) F=(X i)^j*F+X i*rowB i j F := by
    unfold rowB
    rw [show (X i:P N)^(j+1)*F=X i*((X i)^j*F) by rw [pow_succ]; ring,
      chargedPartial_mul,chargedPartial_X,if_pos rfl,one_mul]
  have hC : (C (M+2):P N)=C (M+1)+1 := by
    rw [← map_one (C : ℂ→+*P N),← map_add]
    congr 1
    ring
  rw [rowA,hB,hC]
  ring

/-- The second member of a true adjacent row has the exact
ordinary part (j+1) and Euler-derivative part. -/
theorem unshifted_lower_succ (i : Fin (N+1)) (j : ℕ) (F : P N) :
    rowB i (j+1) F=C ((j:ℂ)+1)*(X i)^j*F+
      (X i)^(j+1)*chargedPartial i F := by
  unfold rowB
  rw [chargedPartial_mul,chargedPartial_Xpow,if_pos rfl,Nat.add_sub_cancel]
  simp [Nat.cast_add,Nat.cast_one]

theorem unshifted_upper (i : Fin (N+1)) (M : ℂ) (j : ℕ) (F : P N) :
    rowA i M j F=C (M+1-(j:ℂ))*(X i)^j*F-
      (X i)^(j+1)*chargedPartial i F := by
  cases j with
  | zero=>simp [rowA,rowB,pow_zero,pow_one]
  | succ j=>
    rw [rowA,unshifted_lower_succ]
    simp [Nat.cast_succ,pow_succ]; ring

/-- End derivative row, exactly j=0. -/
theorem unshifted_first (i : Fin (N+1)) (F : P N) :
    rowB i 0 F=chargedPartial i F := by
  simp [rowB]

/-- For n pairs the actual flux parameter is M=q(2n-1)+n-2.
The last row, divided by q, has the retained m z^(n-1)
multiplication term and the -z^n derivative/q term. -/
theorem unshifted_last (i : Fin (N+1)) (n q : ℕ) (hn : 1≤n) (hq : 0<q)
    (F : P N) :
    C ((q:ℂ)⁻¹)*rowA i ((q:ℂ)*(2*(n:ℂ)-1)+(n:ℂ)-2) (n-1) F=
      C (2*(n:ℂ)-1)*(X i)^(n-1)*F-
      C ((q:ℂ)⁻¹)*(X i)^n*chargedPartial i F := by
  rw [unshifted_upper]
  have hcast : ((n-1:ℕ):ℂ)=(n:ℂ)-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
  rw [hcast,show n-1+1=n by omega]
  have hcoef : (q:ℂ)*(2*(n:ℂ)-1)+(n:ℂ)-2+1-((n:ℂ)-1)=(q:ℂ)*(2*(n:ℂ)-1) := by ring
  rw [hcoef,map_mul]
  have hqn : (q:ℂ)≠0 := by exact_mod_cast hq.ne'
  have hC : C ((q:ℂ)⁻¹)*C (q:ℂ)=(1:P N) := by rw [← map_mul,inv_mul_cancel₀ hqn,map_one]
  calc
    _ = (C ((q:ℂ)⁻¹)*C (q:ℂ))*C (2*(n:ℂ)-1)*(X i)^(n-1)*F-
      C ((q:ℂ)⁻¹)*(X i)^n*chargedPartial i F := by ring
    _ = _ := by rw [hC,one_mul]

end FQHEResearch.JainJK02PhysicalRows
