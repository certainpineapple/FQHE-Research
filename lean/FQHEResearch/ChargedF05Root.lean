import FQHEResearch.ChargedF05Program
import FQHEResearch.ChargedF05ReadTwo

/-! Coordinates at the unmarked level. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {k n : ℕ}

def root (w : Fin k → ℂ) (h : Function.Injective w) : Chart k 0 :=
  ⟨w,h,0,by simp⟩

def one (u : ℂ) : Chart 1 0 := root (fun _ => u) (fun _ _ _ => Subsingleton.elim ..)

def pair (u v : ℂ) (h : u ≠ v) : Chart 2 0 :=
  root ![u,v] (by intro i l; fin_cases i <;> fin_cases l <;> simp [h,Ne.symm h])

def flip (q : Chart 2 0) : Chart 2 0 :=
  root (q.w ∘ Equiv.swap 0 1) (q.distinct.comp (Equiv.swap _ _).injective)

@[simp] theorem flip_zero (q : Chart 2 0) : (flip q).w 0 = q.w 1 := by simp [flip,root]
@[simp] theorem flip_one (q : Chart 2 0) : (flip q).w 1 = q.w 0 := by simp [flip,root]

@[simp] theorem seen_zero (q : Chart k 0) (i : Fin k) : q.seen i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Nat.zero_le (q.seen a))).mp q.count i
    (Finset.mem_univ i)

@[simp] theorem marked_zero (q : Chart k 0) (a : ℕ) : marked q a = 0 := by simp [marked]

theorem W_one (q : Chart 1 0) : W q = Polynomial.X - Polynomial.C (q.w 0) := by
  simp [W]

theorem W_two (q : Chart 2 0) :
    W q = (Polynomial.X - Polynomial.C (q.w 0)) * (Polynomial.X - Polynomial.C (q.w 1)) :=
  Fin.prod_univ_two _

theorem W_flip (q : Chart 2 0) : W (flip q) = W q := by
  rw [W_two,W_two,flip_zero,flip_one,mul_comm]

theorem N_root (p : ℕ) (q : Chart k 0) (hk : 1 ≤ k) (hu : k ≤ 2) :
    N q p = Polynomial.C (JainA05LocalRows.beta p)*(W q).derivative := by
  interval_cases k
  · simp [N,omitRoot,W_one,rate]
  · rw [N_pair,W_two]
    simp [Polynomial.derivative_mul,add_comm]

theorem pin_powers (u : ℂ) (n a : ℕ) :
    pin n u (powers (n+1) a) = C (u^a) + powers n a := by
  rw [powers,Fin.sum_univ_succ]
  simp only [powers,pin,map_add,map_pow,map_sum,chargedResidueHeadSpecialize_X_zero,
    chargedResidueHeadSpecialize_X_succ]

theorem spec_powers (u : ℂ) (n a : ℕ) :
    chargedPairSpecialize n u (powers (n+2) a) = C (u^a) + (C (u^a) + powers n a) := by
  rw [powers,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [powers,map_add,map_pow,map_sum,Fin.succ_zero_eq_one,chargedPairSpecialize_X_zero,
    chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail]

theorem powers_sym (n a : ℕ) : Sym (powers n a) := by
  intro σ
  simp only [powers,map_sum,map_pow,rename_X]
  exact Equiv.sum_comp σ (fun i => (X i : V n)^a)

end FQHEResearch.OrbitalWindow.Mark
