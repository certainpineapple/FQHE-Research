import FQHEResearch.StaticD03Poles
import FQHEResearch.StaticD03TKLimit

/-! Enumerate the three TK displacement coefficients before imposing
antisymmetry. The constant coefficient cancels under antisymmetrization. -/

namespace FQHEResearch.StaticD03.TK
open StaticD01
noncomputable section

def order : Fin 3 → Order 2
  | 0 => ⟨(0,0),by decide⟩
  | 1 => ⟨(1,0),by decide⟩
  | 2 => ⟨(0,1),by decide⟩

theorem sum_order (f : Order 2 → ℝ) :
    ∑ o, f o = f (order 0) + f (order 1) + f (order 2) := by
  have h : Function.Bijective order := by
    refine ⟨?_,?_⟩
    · intro i j; exact (show ∀ i j, order i = order j → i = j by decide) i j
    · exact (show ∀ t, ∃ i, order i = t by decide)
  rw [← Equiv.sum_comp (Equiv.ofBijective order h) f, Fin.sum_univ_three]
  rfl

def signedDegree (a b : ℕ) := (b : ℤ) - a

def first (u : Chart.Product) (k h : ℕ) : ℤ :=
  if k = 1 then signedDegree u.left.z u.right.z
  else if h = 1 then signedDegree u.left.bar u.right.bar else 1

theorem jet_low (u : Chart.Product) (k h : ℕ) (hk : k+h < 2) :
    Chart.planeJet u k h = first u k h := by
  have ht (a b : ℕ) : Chart.signs a b 1 = (b : ℝ) - a := by
    simp [Chart.signs, Finset.sum_range_succ]
    ring
  have he : k = 0 ∧ h = 0 ∨ k = 1 ∧ h = 0 ∨ k = 0 ∧ h = 1 := by omega
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Chart.planeJet, ht, Chart.signs_zero, first, signedDegree]

def integral (u v : Chart.Powers) : ℤ :=
  if u.z + v.bar = u.bar + v.z then
    (Nat.factorial (u.z + v.bar) : ℤ) * 2^(16-(u.z + v.bar)) else 0

theorem integral_eq (u v : Chart.Powers) (hu : u.z ≤ 14) (hv : v.bar ≤ 2) :
    (integral u v : ℝ) = 2^17 * Chart.gaussian u v := by
  unfold integral Chart.gaussian
  split_ifs
  · push_cast
    have hp : (2:ℝ)^17 = 2^(16-(u.z+v.bar)) * 2^(u.z+v.bar+1) := by
      rw [← pow_add, show 16-(u.z+v.bar)+(u.z+v.bar+1) = 17 by omega]
    rw [hp]
    field_simp
    ring
  · simp

def small (u : Chart.Pair) : Prop := u.1.2 ≤ 6 ∧ u.2.2 ≤ 6

theorem small_z (u : Chart.Pair) (hu : small u) (a : Chart.Side) (k h : ℕ) :
    (Chart.exponent (Chart.monomial u a) k h 0 0).z ≤ 14 := by
  have hb (o : Chart.Orb) (b : Bool) : (Chart.powers o b).z ≤ o.2+1 := by
    unfold Chart.powers
    split_ifs <;> simp
    omega
  have := hb u.1 a.1
  have := hb u.2 a.2
  unfold small at hu
  simp only [Chart.exponent, Chart.monomial]
  omega

theorem small_bar (v : Chart.Pair) (a : Chart.Side) (k h : ℕ) :
    (Chart.exponent (Chart.monomial v a) k h 0 0).bar ≤ 2 := by
  have := Chart.powers_bar v.1 a.1
  have := Chart.powers_bar v.2 a.2
  simp only [Chart.exponent, Chart.monomial]
  omega

end
end FQHEResearch.StaticD03.TK