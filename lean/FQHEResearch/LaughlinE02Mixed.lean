import FQHEResearch.LaughlinE01Block

/-! Fixed particle number by polarization. Multiplying the two row
families on the right by the same matrix costs one determinant. -/

open Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b : ℕ} {R : Type} [CommRing R]
abbrev Sq (N : ℕ) (R : Type) := Matrix (Fin N) (Fin N) R

def left (e : Layout N a b) (i : Fin a) := e.symm (.inl i)
def right (e : Layout N a b) (i : Fin b) := e.symm (.inr i)

theorem prod_layout {T : Type} [CommMonoid T] (e : Layout N a b) (f : Fin N → T) :
    ∏ i, f i = (∏ i, f (left e i)) * ∏ j, f (right e j) := by
  rw [← Equiv.prod_comp e.symm f, Fintype.prod_sum_type]
  rfl

theorem layout_size (e : Layout N a b) : N = a+b := by
  simpa using Fintype.card_congr e

def term (e : Layout N a b) (U V : Sq N R) (σ τ : Perm (Fin N)) : R :=
  (∏ i, U (σ (left e i)) (τ (left e i))) * ∏ j, V (σ (right e j)) (τ (right e j))

def eps (R : Type) [CommRing R] (σ : Perm (Fin N)) : R := ((Perm.sign σ : ℤ) : R)

def mixed (e : Layout N a b) (U V : Sq N R) : R :=
  ∑ σ : Perm (Fin N), ∑ τ : Perm (Fin N), eps R σ * eps R τ * term e U V σ τ

def rows (e : Layout N a b) (U V : Sq N R) (σ : Perm (Fin N)) : Sq N R :=
  Matrix.of fun i j => Sum.elim (fun _ => U (σ i) j) (fun _ => V (σ i) j) (e i)

theorem rows_mul (e : Layout N a b) (U V T : Sq N R) (σ : Perm (Fin N)) :
    rows e (U*T) (V*T) σ = rows e U V σ * T := by
  ext i j
  simp only [rows, of_apply, mul_apply]
  cases e i <;> rfl

theorem mixed_det (e : Layout N a b) (U V : Sq N R) :
    mixed e U V = ∑ σ : Perm (Fin N), eps R σ * (rows e U V σ).det := by
  apply Finset.sum_congr rfl
  intro σ _
  rw [← det_transpose, det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [mul_assoc, prod_layout e]
  simp only [eps, term, transpose_apply, rows, of_apply, left, right, Equiv.apply_symm_apply,
    Sum.elim_inl, Sum.elim_inr]

theorem mixed_mul (e : Layout N a b) (U V T : Sq N R) :
    mixed e (U*T) (V*T) = mixed e U V * T.det := by
  rw [mixed_det, mixed_det, Finset.sum_mul]
  simp only [rows_mul, det_mul, mul_assoc]

end FQHEResearch.Laughlin.Boson
