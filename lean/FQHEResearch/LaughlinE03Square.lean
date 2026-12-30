import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Appendix E, (45). We number the polynomial variables from the leading
coefficient down. The unused variables are kept to make all shifts endomorphisms.
Only the first s variables enter the filtration. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial

abbrev P := MvPolynomial ℕ ℂ

def Z : ℕ → Polynomial P
  | 0 => 1
  | s+1 => C (MvPolynomial.X s) + X * Z s

def z (s i : ℕ) := (Z s).coeff i

def q (s i : ℕ) := (Z s * Z s).coeff i

def I (s : ℕ) : ℕ → Ideal P
  | 0 => ⊥
  | m+1 => I s m ⊔ Ideal.span {q s m}

def L (s m : ℕ) := I s m ⊔ Ideal.span {z s 0}

def A (s m : ℕ) := L s (m+1) ⊔ Ideal.span {z s 1}

variable (s i m : ℕ)

@[simp] theorem z_zero : z 0 0 = 1 := by simp [z, Z]

@[simp] theorem z_head : z (s+1) 0 = MvPolynomial.X s := by simp [z, Z]

@[simp] theorem z_tail : z (s+1) (i+1) = z s i := by simp [z, Z, coeff_X_mul]

theorem z_ne : z s 0 ≠ 0 := by
  cases s with
  | zero => simp
  | succ t => rw [z_head]; exact MvPolynomial.X_ne_zero t

theorem q_zero : q s 0 = z s 0 * z s 0 := mul_coeff_zero _ _

theorem coeff_prod (p r : Polynomial P) (n : ℕ) :
    (p * r).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i * r.coeff (n-i) :=
  (coeff_mul _ _ _).trans (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * r.coeff j) n)

theorem q_one : q s 1 = 2 * (z s 0 * z s 1) := by
  simp only [q, z, coeff_prod,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_self, tsub_zero]
  ring

theorem q_tail : q (s+1) (i+2) = q s i + 2 * (z (s+1) 0 * z (s+1) (i+2)) := by
  have he : Z (s+1) * Z (s+1) =
      X * (X * (Z s * Z s)) + C (MvPolynomial.X s) * Z (s+1) +
        C (MvPolynomial.X s) * Z (s+1) - C (MvPolynomial.X s * MvPolynomial.X s) := by
    rw [map_mul, Z]; ring
  rw [q, he, coeff_sub, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul,
    coeff_C_mul, coeff_C, if_neg (by omega), z_head]
  unfold q z
  ring

theorem I_mono {n : ℕ} (h : m ≤ n) : I s m ≤ I s n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [I]; exact le_sup_of_le_left ih

theorem q_mem {i m : ℕ} (h : i < m) : q s i ∈ I s m := by
  apply I_mono s (i+1) h
  rw [I]
  exact Submodule.mem_sup_right (Ideal.subset_span (by simp))

theorem I_le {J : Ideal P} (h : ∀ j < m, q s j ∈ J) : I s m ≤ J := by
  induction m with
  | zero => rw [I]; exact bot_le
  | succ m ih =>
    rw [I]
    exact sup_le (ih fun j hj => h j (by omega)) ((Ideal.span_singleton_le_iff_mem J).mpr
      (h m (by omega)))

theorem mem_extend {J : Ideal P} {f g : P} :
    f ∈ J ⊔ Ideal.span {g} ↔ ∃ p : P, f - p * g ∈ J := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    exact ⟨p, by simpa⟩
  · rintro ⟨p,hp⟩
    exact Submodule.mem_sup.mpr ⟨_,hp,_,Ideal.mem_span_singleton'.mpr ⟨p,rfl⟩,
      sub_add_cancel _ _⟩

theorem cast_unit {n : ℕ} (h : 0 < n) : IsUnit (n : P) := by
  have hu : IsUnit (n : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr h.ne')
  simpa using hu.map (algebraMap ℂ P)

end FQHEResearch.LaughlinE03