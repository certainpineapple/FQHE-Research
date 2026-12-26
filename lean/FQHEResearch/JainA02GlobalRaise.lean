import FQHEResearch.JainA02PhysicalSU2
import FQHEResearch.ChargedRowOperatorCommutation
import FQHEResearch.JainA02HighestWeightDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02GlobalRaise
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainRowDerivativeLoss

noncomputable def globalRaise {N : ℕ} (f : P N) : P N := clusterRaise Finset.univ f

theorem globalRaise_add {N : ℕ} (f g : P N) :
    globalRaise (f+g)=globalRaise f+globalRaise g:=vector_add (N:=N) Finset.univ 0 f g

theorem globalRaise_sub {N : ℕ} (f g : P N) :
    globalRaise (f-g)=globalRaise f-globalRaise g:=vector_sub (N:=N) Finset.univ 0 f g

theorem globalRaise_mul {N : ℕ} (f g : P N) :
    globalRaise (f*g)=globalRaise f*g+f*globalRaise g:=vector_mul (N:=N) Finset.univ 0 f g

theorem globalRaise_C {N : ℕ} (c : ℂ) :
    globalRaise (C c:P N)=0:=vector_C (N:=N) Finset.univ 0 c

theorem globalRaise_C_mul {N : ℕ} (c : ℂ) (f : P N) :
    globalRaise (C c*f)=C c*globalRaise f:=vector_C_mul (N:=N) Finset.univ 0 c f

theorem globalRaise_X {N : ℕ} (i : Fin (N+1)) : globalRaise (X i:P N)=1 := by
  exact (vector_X Finset.univ 0 i (Finset.mem_univ i)).trans (pow_zero _)

theorem globalRaise_sum {N : ℕ} {J : Type*} (S : Finset J) (f : J→P N) :
    globalRaise (∑ j∈S,f j)=∑ j∈S,globalRaise (f j):=FQHEResearch.JainA02HighestWeightDegree.vector_sum (N:=N) Finset.univ 0 S f

theorem globalRaise_partial {N : ℕ} (i : Fin (N+1)) (f : P N) :
    globalRaise (chargedPartial i f)=chargedPartial i (globalRaise f) := by
  unfold globalRaise clusterRaise vectorField
  simp only [pow_zero,one_mul]
  rw [FQHEResearch.JainA02ClusterLie.partial_sum]
  exact Finset.sum_congr rfl (fun j _=>chargedPartial_commute j i f)

theorem globalRaise_powX {N : ℕ} (i : Fin (N+1)) (j : ℕ) :
    globalRaise ((X i:P N)^j)=C (j:ℂ)*(X i)^(j-1) := by
  induction j with
  | zero=>simpa using (globalRaise_C (N:=N) 1)
  | succ j ih=>
    rw [pow_succ,globalRaise_mul,ih,globalRaise_X,mul_one]
    cases j with
    | zero=>simp
    | succ j=>simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ,map_add,map_one]; ring

theorem globalRaise_diff {N : ℕ} (i j : Fin (N+1)) :
    globalRaise (X i-X j:P N)=0 := by rw [globalRaise_sub,globalRaise_X,globalRaise_X,sub_self]

/-- Actual unshifted bar-v row is derivative of z^j times
input. This naturally handles j=a=0 without negative powers. -/
noncomputable def rowB {N : ℕ} (i : Fin (N+1)) (j : ℕ) (f : P N) : P N :=
  chargedPartial i ((X i)^j*f)

/-- Actual unshifted bar-u row from Eq9, same physical M. -/
noncomputable def rowA {N : ℕ} (i : Fin (N+1)) (M : ℂ) (j : ℕ) (f : P N) : P N :=
  C (M+1)*(X i)^j*f-X i*rowB i j f

theorem partial_C_mul {N : ℕ} (i : Fin (N+1)) (c : ℂ) (f : P N) :
    chargedPartial i (C c*f)=C c*chargedPartial i f := by
  rw [chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]

/-- Physical full shell raising commutator: lower row j
mixes only with its adjacent lower row j−1. -/
theorem globalRaise_rowB {N : ℕ} (i : Fin (N+1)) (j : ℕ) (f : P N) :
    globalRaise (rowB i j f)=rowB i j (globalRaise f)+C (j:ℂ)*rowB i (j-1) f := by
  unfold rowB
  rw [globalRaise_partial,globalRaise_mul,globalRaise_powX,chargedPartial_add]
  rw [mul_assoc,partial_C_mul]
  ring

/-- Physical full shell upper row commutator: adjacent
upper row j−1 and the same-j lower row. Hence each term
is a repeated-row determinant (and vanishes globally). -/
theorem globalRaise_rowA {N : ℕ} (i : Fin (N+1)) (M : ℂ) (j : ℕ) (f : P N) :
    globalRaise (rowA i M j f)=rowA i M j (globalRaise f)+
      C (j:ℂ)*rowA i M (j-1) f-rowB i j f := by
  unfold rowA
  rw [globalRaise_sub,mul_assoc,globalRaise_C_mul,globalRaise_mul,globalRaise_powX,
    globalRaise_mul,globalRaise_X,one_mul,globalRaise_rowB]
  ring

/-- Literal shifted Eq9 row is one factor z_i times the
actual unshifted row, without any Laurent object. -/
theorem shifted_row_eq_unshifted {N : ℕ} (i : Fin (N+1)) (M : ℂ) (j : ℕ) (b : Bool) (f : P N) :
    shiftedRowOp (@chargedPartial N) M j b i f=
      X i*(if b then rowA i M j f else rowB i j f) := by
  have he := derivative_pow (@chargedPartial N) (charged_laws N) i (X i:P N) j
  have hx : chargedPartial i (X i:P N)=1:=by simp [chargedPartial_X]
  rw [hx,mul_one] at he
  unfold shiftedRowOp rowA rowB
  rw [chargedPartial_mul,he]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
    cases j <;> simp only [Nat.cast_zero,map_zero,zero_mul,pow_zero,one_mul,Nat.succ_sub_one,pow_succ,
      Nat.cast_succ,map_add,map_one,map_sub,map_natCast] <;> ring

end FQHEResearch.JainA02GlobalRaise
