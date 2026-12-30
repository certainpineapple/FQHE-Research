import FQHEResearch.LaughlinE03Top
import FQHEResearch.LaughlinE01Block

/-! Adding a particle at the outer pole preserves a copy of the
smaller coefficient block, up to a common nonzero factor. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin Matrix

variable {N a b A B : ℕ} {d : ℤ}

def extend (e : Layout N a b) : Layout (N+1) a (b+1) where
  toFun := Fin.cases (.inr 0) (fun i => Sum.map id Fin.succ (e i))
  invFun := Sum.elim (fun i => (e.symm (.inl i)).succ)
    (Fin.cases 0 fun j => (e.symm (.inr j)).succ)
  left_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      obtain ⟨t,rfl⟩ := e.symm.surjective i
      cases t <;> simp
  right_inv t := by
    cases t with
    | inl i => simp
    | inr j => cases j using Fin.cases <;> simp

def frozen (y : Orb 3 b B d) : Orb 3 (b+1) (B+3) d :=
  ⟨Fin.cons 0 (fun i => 3 + y.val i), fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp only [Fin.cons_succ]; have := y.property.1 i; omega, by
    have h : root 3 (b+1) = root 3 b + 3*b := by
      simp [root, Nat.choose_succ_succ, Nat.mul_add, Nat.add_comm]
    rw [Fin.sum_univ_succ, h]
    simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_zero, Nat.cast_add, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, y.property.2]
    push_cast
    ring⟩

theorem join_frozen (e : Layout N a b) (hn : 1 ≤ N) (x : Exp a) (y : Orb 3 b B d) :
    join (extend e) x (Laughlin.flip (flux 3 (N+1)) (frozen y).val) =
      Fin.cons (3*N) (join e x (Laughlin.flip (flux 3 N) y.val)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [join, extend, Laughlin.flip, frozen, flux]
  | succ i =>
    simp only [join, extend, Equiv.coe_fn_mk, Function.comp_apply, Fin.cases_succ, Fin.cons_succ]
    cases e i with
    | inl j => rfl
    | inr j =>
      change 3 * (N+1-1) - (Fin.cons 0 (fun i => 3 + y.val i) : Exp (b+1)) j.succ =
        3 * (N-1) - y.val j
      rw [Fin.cons_succ]
      omega

theorem columns_le {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (f : K → J) :
    (A.submatrix id f).rank ≤ A.rank := by
  rw [← rank_transpose, ← rank_transpose A]
  apply rank_ker_le
  intro v hv
  funext k
  exact congrFun hv (f k)

theorem freeze_rank (e : Layout N a b) (hn : 1 ≤ N) (A B : ℕ) (d : ℤ) :
    (block e 3 A B d).rank ≤ (block (extend e) 3 A (B+3) d).rank := by
  have he : (block (extend e) 3 A (B+3) d).submatrix id frozen =
      ((-1 : ℂ)^N)^3 • block e 3 A B d := by
    ext x y
    rw [submatrix_apply, id_eq, block, of_apply, join_frozen e hn, freeze_top]
    rfl
  have h := columns_le (block (extend e) 3 A (B+3) d) (frozen (B := B))
  rw [he, rank_scalar _ _ (by simp)] at h
  exact h

end FQHEResearch.LaughlinE03