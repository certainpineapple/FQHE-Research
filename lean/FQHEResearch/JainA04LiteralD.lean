import FQHEResearch.JainA04LiteralMatrices

open Matrix
open scoped BigOperators
namespace FQHEResearch.JainA04LiteralD
open FQHEResearch.JainA04LiteralMatrices

noncomputable def MD (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  MS x + (3:ℝ) • MR

noncomputable def E (x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-x,x;-x,x]

theorem E_eq_MD_add (x : ℝ) : E x = MD x + (2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E,MD,MS,MR,Matrix.one_apply] <;> ring

theorem E_square (x : ℝ) : E x ^ 2 = 0 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- Literal original M_D^l=(-2)^l(I-lE/2). -/
theorem MD_pow (x : ℝ) (l : ℕ) :
    MD x ^ l = ((-2:ℝ)^l) •
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)-((l:ℝ)/2) • E x) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ,ih]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [MD,E,MS,MR,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two,
        pow_succ,Nat.cast_succ] <;> ring

def e : Fin 2 → ℝ := ![1,0]

/-- Literal original interior contraction. -/
theorem interior (x : ℝ) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul e (MD x ^ l)) e =
      (-2:ℝ)^l*(1+(l:ℝ)*x/2) := by
  rw [MD_pow]
  change (∑ i : Fin 2,(∑ j : Fin 2, (e) j *
    (((-2:ℝ)^l) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)-((l:ℝ)/2) • E x)) j i)*(e) i) = _
  simp only [Fin.sum_univ_two]
  simp [e,E,rowVector,endpointColumn,Matrix.one_apply] <;> ring

theorem left_raw (x : ℝ) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (MD x ^ l)) e =
      (-2:ℝ)^l*x*(1+(l:ℝ)) := by
  rw [MD_pow]
  change (∑ i : Fin 2,(∑ j : Fin 2, (rowVector (x,2-x)) j *
    (((-2:ℝ)^l) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)-((l:ℝ)/2) • E x)) j i)*(e) i) = _
  simp only [Fin.sum_univ_two]
  simp [e,E,rowVector,endpointColumn,Matrix.one_apply] <;> ring

theorem right_raw (x : ℝ) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul e (MD x ^ l)) (endpointColumn x) =
      (-2:ℝ)^l*x*(1+(l:ℝ)) := by
  rw [MD_pow]
  change (∑ i : Fin 2,(∑ j : Fin 2, (e) j *
    (((-2:ℝ)^l) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)-((l:ℝ)/2) • E x)) j i)*(endpointColumn x) i) = _
  simp only [Fin.sum_univ_two]
  simp [e,E,rowVector,endpointColumn,Matrix.one_apply] <;> ring

theorem endpoint (x : ℝ) (hx : x≠0) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (MD x ^ l)) e / x =
      (-2:ℝ)^l*(1+(l:ℝ)) ∧
    Matrix.dotProduct (Matrix.vecMul e (MD x ^ l)) (endpointColumn x) / x =
      (-2:ℝ)^l*(1+(l:ℝ)) := by
  rw [left_raw,right_raw]
  constructor <;> field_simp [hx] <;> ring

theorem allD_raw (x : ℝ) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (MD x ^ l)) (endpointColumn x) =
      (-2:ℝ)^l*(2*((l:ℝ)+2)*x-4) := by
  rw [MD_pow]
  change (∑ i : Fin 2,(∑ j : Fin 2, (rowVector (x,2-x)) j *
    (((-2:ℝ)^l) • ((1 : Matrix (Fin 2) (Fin 2) ℝ)-((l:ℝ)/2) • E x)) j i)*(endpointColumn x) i) = _
  simp only [Fin.sum_univ_two]
  simp [e,E,rowVector,endpointColumn,Matrix.one_apply] <;> ring

/-- Literal original all-D normalized contraction, n=l+2. -/
theorem allD (x : ℝ) (n : ℕ) (hn : 2≤n) :
    Matrix.dotProduct (Matrix.vecMul (rowVector (x,2-x)) (MD x ^ (n-2))) (endpointColumn x) / x^2 =
      (-2:ℝ)^(n-2)*(2*(n:ℝ)*x-4)/x^2 := by
  rw [allD_raw,Nat.cast_sub hn]
  ring

end FQHEResearch.JainA04LiteralD
