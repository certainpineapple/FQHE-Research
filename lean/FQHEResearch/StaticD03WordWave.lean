import FQHEResearch.StaticD03Tests
import FQHEResearch.StaticD03NoKernel

/-! Expand each Landau orbital as a polynomial with independent bar
variables. The upper orbital is z̄ z^r − r z^(r−1). -/

namespace FQHEResearch.StaticD03.Chart
open MvPolynomial Plane
noncomputable section

variable {s : ℕ} {ι : Type} [Fintype ι]

def scalar : ℝ →+* P s := (C : ℂ →+* P s).comp Complex.ofRealHom

def side (o : Orb) (b : Bool) : Bool := xor o.1 b

def top (o : Orb) (b : Bool) := (powers o (side o b)).z

def c (o : Orb) (b : Bool) := coeff o (side o b) 0

theorem side_bar (o : Orb) (b : Bool) :
    (powers o (side o b)).bar = if b then 1 else 0 := by
  obtain ⟨a,r⟩ := o
  cases a <;> cases b <;> rfl

def atom (i : Fin s) (o : Orb) (b : Bool) : P s :=
  scalar (c o b) * X i ^ top o b

def productWave (u : Word s) (b : Pattern s) : P s :=
  ∏ i, atom i (u i) (b i)

def superpose (u : ι → Word s) (x : ι → ℝ) : Wave s :=
  fun b => ∑ i, scalar (x i) * productWave (u i) b

def wave (p : ℕ) (u : ι → Word s) (x : ι → ℝ) : Wave s :=
  superpose (assign u) (signed s p x)

theorem wave_zero (p : ℕ) (u : ι → Word s) : wave p u 0 = 0 := by
  funext b
  simp [wave, superpose, signed]

theorem exchange_swap {i j : Fin s} (h : i ≠ j) (l : ℕ) (σ : Equiv.Perm (Fin s)) :
    exchange (l+1) (σ * Equiv.swap i j) = exchange (l+1) σ * (-1)^l := by
  simp [exchange, Equiv.Perm.sign_swap h]
  rw [neg_pow, mul_comm]

theorem rename_wave (i j : Fin s) (u : Word s) (b : Pattern s) :
    rename (Equiv.swap i j) (productWave u b) =
      productWave (u ∘ Equiv.swap i j) (b ∘ Equiv.swap i j) := by
  unfold productWave
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun k => ?_
  simp [atom, scalar]

theorem wave_statistics {n : ℕ} (l : ℕ) (u : ι → Word (n+1)) (x : ι → ℝ) :
    Statistics l (wave (l+1) u x) := by
  intro i j hij b
  simp only [wave, superpose, Fintype.sum_prod_type, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let e := Equiv.mulRight (Equiv.swap i j : Equiv.Perm (Fin (n+1)))
  refine Fintype.sum_equiv e _ _ ?_
  intro σ
  change rename (Equiv.swap i j) (scalar (x k * exchange (l+1) σ) *
    productWave (u k ∘ σ) b) = (-1)^l * (scalar (x k * exchange (l+1) (σ * Equiv.swap i j)) *
    productWave ((u k ∘ σ) ∘ Equiv.swap i j) (b ∘ Equiv.swap i j))
  rw [map_mul, rename_wave, exchange_swap hij]
  have h : (-1 : P (n+1))^l * (-1 : P (n+1))^l = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  simp only [scalar, RingHom.comp_apply, rename_C, map_mul, map_pow, map_neg, map_one]
  linear_combination
    -(C (Complex.ofRealHom (x k)) * C (Complex.ofRealHom (exchange (l+1) σ)) *
      productWave ((u k ∘ σ) ∘ Equiv.swap i j) (b ∘ Equiv.swap i j)) * h

end
end FQHEResearch.StaticD03.Chart