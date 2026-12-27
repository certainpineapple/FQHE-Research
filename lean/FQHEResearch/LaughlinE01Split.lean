import FQHEResearch.LaughlinE01Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Separate the two sets of particle labels, with arbitrary placement. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

abbrev Layout (N a b : ℕ) := Fin N ≃ Fin a ⊕ Fin b
abbrev Nested (a b : ℕ) := MvPolynomial (Fin b) (P a)

variable {N a b : ℕ}

def join (e : Layout N a b) (x : Exp a) (y : Exp b) : Exp N := Sum.elim x y ∘ e
def north (e : Layout N a b) (q : Exp N) : Exp a := q ∘ e.symm ∘ Sum.inl
def south (e : Layout N a b) (q : Exp N) : Exp b := q ∘ e.symm ∘ Sum.inr

@[simp] theorem north_join (e : Layout N a b) (x : Exp a) (y : Exp b) :
    north e (join e x y) = x := by funext i; simp [north, join]

@[simp] theorem south_join (e : Layout N a b) (x : Exp a) (y : Exp b) :
    south e (join e x y) = y := by funext i; simp [south, join]

@[simp] theorem join_parts (e : Layout N a b) (q : Exp N) :
    join e (north e q) (south e q) = q := by
  funext i
  obtain ⟨u,rfl⟩ := e.symm.surjective i
  cases u <;> simp [join, north, south]

def separate (e : Layout N a b) : P N →ₗ[ℂ] Nested a b :=
  Finsupp.lsum ℂ (fun q : Fin N →₀ ℕ =>
    LinearMap.toSpanSingleton ℂ _ (monomial (idx (south e q)) (mono (north e q))))

theorem separate_mono (e : Layout N a b) (q : Exp N) :
    separate e (mono q) = monomial (idx (south e q)) (mono (north e q)) := by
  let v := fun z : Fin N →₀ ℕ =>
    LinearMap.toSpanSingleton ℂ (Nested a b) (monomial (idx (south e z)) (mono (north e z)))
  exact (Finsupp.lsum_single ℂ v (idx q) (1 : ℂ)).trans (one_smul ℂ _)

theorem separate_mul (e : Layout N a b) (f g : P N) :
    separate e (f*g) = separate e f * separate e g := by
  induction f using poly_induction with
  | ha _ _ hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | hs _ _ hp => rw [smul_mul_assoc, map_smul, hp, map_smul, smul_mul_assoc]
  | hm p =>
    induction g using poly_induction with
    | ha _ _ hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
    | hs _ _ hp => rw [mul_smul_comm, map_smul, hp, map_smul, mul_smul_comm]
    | hm q =>
      rw [mono_mul, separate_mono, separate_mono, separate_mono, monomial_mul, mono_mul]
      congr 2
      ext i; rfl

theorem separate_pow (e : Layout N a b) (f : P N) (m : ℕ) (hm : 0 < m) :
    separate e (f^m) = separate e f ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [pow_succ, separate_mul, ih, pow_succ]

theorem coeff_separate (e : Layout N a b) (f : P N) (x : Exp a) (y : Exp b) :
    coeff (idx x) (coeff (idx y) (separate e f)) = coeff (idx (join e x y)) f := by
  induction f using poly_induction with
  | ha _ _ hp hq => simp only [map_add, coeff_add, hp, hq]
  | hs _ _ hp => simp only [map_smul, coeff_smul, hp]
  | hm p =>
    rw [separate_mono, coeff_monomial]
    by_cases h : p = join e x y
    · subst p; simp [mono, coeff_monomial]
    conv_rhs => rw [mono, coeff_monomial, if_neg (fun h' => h (Finsupp.equivFunOnFinite.symm.injective h'))]
    split
    · next hy =>
      rw [mono, coeff_monomial, if_neg]
      intro hx
      have hx' := Finsupp.equivFunOnFinite.symm.injective hx
      have hy' := Finsupp.equivFunOnFinite.symm.injective hy
      exact h (by rw [← hx', ← hy', join_parts])
    · exact coeff_zero _

end FQHEResearch.Laughlin
