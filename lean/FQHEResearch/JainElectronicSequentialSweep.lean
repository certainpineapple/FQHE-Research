import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import FQHEResearch.JainElectronicLocalAggregation

open scoped BigOperators
namespace FQHEResearch.JainElectronicSequentialSweep

variable {A : Type*} [Fintype A]

/-- Exact ordered finite assignment, represented by head and tail;
the map is an equivalence, so no configurations are missed. -/
def headTailEquiv (n : ℕ) : (A × (Fin n → A)) ≃ (Fin (n+1) → A) where
  toFun p := Fin.cons p.1 p.2
  invFun a := (a 0,fun i => a i.succ)
  left_inv p := by
    rcases p with ⟨x,a⟩
    apply Prod.ext
    · rfl
    · funext i
      simp
  right_inv a := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i
      simp

/-- Recursive term of a concrete assignment, retaining all factors.
Each consumed pair contributes its weight and its adjacent bond. -/
noncomputable def pathTerm (x : A → ℝ) :
    (n : ℕ) → (Fin n → A → ℝ) → (Fin n → A) → (ℝ → ℝ) → ℝ → ℝ
  | 0,_,_,L,v => L v
  | n+1,W,a,L,v =>
      pathTerm x n (fun i => W i.succ) (fun i => a i.succ)
        (fun y => W 0 (a 0)*L (x (a 0))*(1+x (a 0)+y)) v

/-- Sum over a finite family of initial functions is interchangeable
with a fixed path term. This is an exact finite Fubini operation. -/
theorem pathTerm_sum_left {B : Type*} [Fintype B] (x : A → ℝ)
    (n : ℕ) (W : Fin n → A → ℝ) (a : Fin n → A)
    (L : B → ℝ → ℝ) (v : ℝ) :
    (∑ b,pathTerm x n W a (L b) v)=
      pathTerm x n W a (fun y => ∑ b,L b y) v := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [pathTerm]
    rw [ih]
    congr 1
    funext y
    rw [Finset.mul_sum,Finset.sum_mul]

/-- Sequential contraction is the sum over every finite assignment,
not an alternative definition of the full coefficient. -/
noncomputable def indexedSweep (x : A → ℝ) :
    (n : ℕ) → (Fin n → A → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0,_,L,v => L v
  | n+1,W,L,v =>
      indexedSweep x n (fun i => W i.succ)
        (fun y => ∑ b,W 0 b*L (x b)*(1+x b+y)) v

theorem exact_finite_sequential_sweep (x : A → ℝ) (n : ℕ)
    (W : Fin n → A → ℝ) (L : ℝ → ℝ) (v : ℝ) :
    (∑ a : Fin n → A, pathTerm x n W a L v)=indexedSweep x n W L v := by
  classical
  induction n generalizing L with
  | zero =>
    simp [pathTerm,indexedSweep]
  | succ n ih =>
    rw [← (headTailEquiv (A:=A) n).sum_comp,Fintype.sum_prod_type]
    simp only [headTailEquiv,Equiv.coe_fn_mk,pathTerm,Fin.cons_zero,Fin.cons_succ]
    rw [Finset.sum_comm]
    simp_rw [pathTerm_sum_left]
    exact ih (fun i => W i.succ) _

/-- Actual adjacent coordinate including the fixed right boundary. -/
noncomputable def nextCoord (x : A → ℝ) {n : ℕ} (a : Fin n → A) (v : ℝ) (i : Fin n) : ℝ :=
  if h : i.val+1<n then x (a ⟨i.val+1,h⟩) else v

theorem nextCoord_tail (x : A → ℝ) {n : ℕ} (a : Fin (n+1) → A)
    (v : ℝ) (i : Fin n) :
    nextCoord x a v i.succ=nextCoord x (fun j => a j.succ) v i := by
  unfold nextCoord
  have he : i.succ.val+1<n+1 ↔ i.val+1<n := by simp <;> omega
  by_cases h : i.val+1<n
  · rw [dif_pos (he.mpr h),dif_pos h]
    congr 2
  · rw [dif_neg (fun hn => h (he.mp hn)),dif_neg h]

/-- For a nonempty path, the recursively consumed product is
literally the product of all local weights, left endpoint and
all neighboring factors, with the last bond to fixed v. -/
theorem pathTerm_product (x : A → ℝ) (n : ℕ)
    (W : Fin (n+1) → A → ℝ) (a : Fin (n+1) → A)
    (L : ℝ → ℝ) (v : ℝ) :
    pathTerm x (n+1) W a L v =
      (∏ i,W i (a i))*L (x (a 0))*
        ∏ i : Fin (n+1), (1+x (a i)+nextCoord x a v i) := by
  induction n generalizing L with
  | zero =>
    simp [pathTerm,Fin.prod_univ_one,nextCoord] <;> ring
  | succ n ih =>
    rw [pathTerm,ih]
    have hW : (∏ i : Fin (n+2),W i (a i)) = W 0 (a 0)*(∏ i : Fin (n+1),W i.succ (a i.succ)) := Fin.prod_univ_succ _
    have hB : (∏ i : Fin (n+2),(1+x (a i)+nextCoord x a v i)) = (1+x (a 0)+nextCoord x a v 0)*(∏ i : Fin (n+1),(1+x (a i.succ)+nextCoord x a v i.succ)) := Fin.prod_univ_succ _
    rw [hW,hB]
    simp_rw [nextCoord_tail]
    have hnext : nextCoord x a v 0=x (a (Fin.succ 0)) := by
      unfold nextCoord
      rw [dif_pos (by simp)]
      apply congrArg x
      apply congrArg a
      apply Fin.ext
      rfl
    rw [hnext]
    ring

end FQHEResearch.JainElectronicSequentialSweep
