import FQHEResearch.ChargedVandermondeExpansion
import Mathlib.Data.Fin.Tuple.Sort

/-! Paper X, (1)–(6). Orbital tuples, rectangles and labelled monomials. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

abbrev P (s : ℕ) := MvPolynomial (Fin s) ℂ
abbrev Exp (s : ℕ) := Fin s → ℕ
abbrev Δ (s : ℕ) : P s := chargedVandermonde

def width (m s ℓ : ℕ) : ℤ :=
  ℓ - 1 - (((m+1)/2 : ℕ) : ℤ) * (s - 1 : ℤ)

def root (m s : ℕ) := m * s.choose 2

/-- Weakly increasing parts with zeros on the left. -/
def Rect (s : ℕ) (t d : ℤ) :=
  {q : Exp s // 0 ≤ t ∧ Monotone q ∧ (∀ i, (q i : ℤ) ≤ t) ∧ (∑ i, (q i : ℤ)) = d}

instance (s : ℕ) (t d : ℤ) : Fintype (Rect s t d) := by
  classical
  let F : Rect s t d → Fin s → Fin (t.toNat+1) :=
    fun q i => ⟨q.val i, by have := q.property.2.2.1 i; omega⟩
  exact Fintype.ofInjective F (fun x y h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

def count (s : ℕ) (t d : ℤ) : ℕ := Fintype.card (Rect s t d)

/-- Orbitals on the south side are numbered from the south pole. -/
def Orb (m s ℓ : ℕ) (d : ℤ) :=
  {q : Exp s // (∀ i, q i < ℓ) ∧ (∑ i, (q i : ℤ)) = root m s + d}

instance (m s ℓ : ℕ) (d : ℤ) : Fintype (Orb m s ℓ d) := by
  classical
  let F : Orb m s ℓ d → Fin s → Fin ℓ := fun q i => ⟨q.val i, q.property.1 i⟩
  exact Fintype.ofInjective F (fun x y h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

variable {s : ℕ}

abbrev idx (q : Exp s) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm q

def mono (q : Exp s) : P s := monomial (idx q) 1

theorem mono_mul (q v : Exp s) : mono q * mono v = mono (q + v) := by
  have h : idx (q + v) = idx q + idx v := by ext; rfl
  rw [mono, mono, mono, monomial_mul, h, one_mul]

theorem poly_induction {C : P s → Prop} (f : P s)
    (hm : ∀ q, C (mono q)) (ha : ∀ p q, C p → C q → C (p+q))
    (hs : ∀ (c : ℂ) p, C p → C (c • p)) : C f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have h := hs a _ (hm (Finsupp.equivFunOnFinite d))
    simpa [mono, idx, smul_monomial] using h
  | add p q hp hq => exact ha p q hp hq

theorem rename_mono (σ : Perm (Fin s)) (q : Exp s) :
    rename σ (mono q) = mono (q ∘ σ.symm) := by
  rw [mono, mono, rename_monomial]
  congr 2
  ext i
  exact Finsupp.mapDomain_equiv_apply _ i

theorem read_rename (σ : Perm (Fin s)) (q : Exp s) (f : P s) :
    coeff (idx q) (rename σ f) = coeff (idx (q ∘ σ)) f := by
  have h : Finsupp.mapDomain σ (idx (q ∘ σ)) = idx q := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply, idx]
  rw [← h, coeff_rename_mapDomain _ σ.injective]

theorem rename_delta (σ : Perm (Fin s)) :
    rename σ (Δ s) = ((Perm.sign σ : ℤ) : P s) * Δ s := by
  let V := (Matrix.vandermonde (fun i : Fin s => (X i : P s))).transpose
  have h : Δ s = V.det := by rw [Δ, chargedVandermonde_eq_det]; simp [V]
  rw [h]
  change (rename σ).toRingHom V.det = _
  rw [RingHom.map_det]
  have he : (rename σ).toRingHom.mapMatrix V = V.submatrix id σ := by
    ext i j : 1
    change rename σ ((X j : P s)^i.val) = (X (σ j) : P s)^i.val
    rw [map_pow, rename_X]
  rw [he, Matrix.det_permute']

theorem rename_even (σ : Perm (Fin s)) (r : ℕ) :
    rename σ (Δ s ^ (2*r)) = Δ s ^ (2*r) := by
  have h : ((Perm.sign σ : ℤ) : P s)^2 = 1 := by
    rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
  rw [map_pow, rename_delta, mul_pow, pow_mul, h, one_pow, one_mul]

end FQHEResearch.Laughlin
