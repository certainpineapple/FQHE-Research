import FQHEResearch.ChargedF05Regular
import FQHEResearch.ChargedF05Weights

/-! Single and double marker tables. The power of the center
difference is 2b, with b free singleton variables at the initial level. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {k j n p : ℕ}

def Table (a : ∀ _ j : ℕ, Chart k j → ℂ) (F : Symbol k)
    (n j : ℕ) (q : Chart k j) : V n := C (a n j q) * realize q n F

theorem table_build (hp : 2 ≤ p) (hk : 1 ≤ k) (hu : k ≤ 2)
    (hn : ∀ q : Chart k 0, Normal p n q) (F : Symbol k)
    (a : ∀ _ j : ℕ, Chart k j → ℂ)
    (hr : ∀ n j, a n j ∈ coeffs k j)
    (he : ∀ n j q i, a (n+1) j q = marker p q i * a n (j+1) (push q i)) :
    Built p (Table a F n 0) := by
  apply ladder (by omega) hk hu (regular hp k) (Table a F) _ _ _ hn
  · intro m r
    have hc : Family (coeffs k r) (fun q => (C (a m r q) : V m)) := by
      simpa only [smul_eq_C_mul,mul_one] using Family.scale (hr m r) (Family.const (1 : V m))
    exact hc.mul (reg_realize m F)
  · intro m r q σ
    rw [Table,map_mul,rename_C,symmetry]
  · intro m r q i
    rw [Table,Table,map_mul,pin_realize,show pin m _ (C _) = C (a (m+1) r q) from
      chargedResidueHeadSpecialize_C ..,he,map_mul,mul_assoc]

theorem single_table (hp : 2 ≤ p) (hn : ∀ q : Chart 1 0, Normal p n q) (F : Symbol 1) :
    Built p (fun q : Chart 1 0 => realize q n F) := by
  have h := table_build hp (by decide) (by decide) hn F
    (fun _ _ q => oneWeight p q) (fun _ _ => constant_mem _)
    (fun _ _ q i => one_step (by omega) q i)
  unfold Table at h
  simpa only [oneWeight,rising,Finset.range_zero,Finset.prod_empty,inv_one,map_one,
    one_mul] using h

theorem double_table (hp : 2 ≤ p) (hn : ∀ q : Chart 2 0, Normal p n q) (F : Symbol 2) :
    Built p (fun q : Chart 2 0 => C (gap q ^ (2*n)) * realize q n F) := by
  have h := table_build hp (by decide) (by decide) hn F
    (fun m _ q => doubleWeight p m q) (fun m _ => double_mem p m)
    (fun m _ q i => double_step (by omega) m q i)
  have he (q : Chart 2 0) : doubleWeight p n q = gap q ^ (2*n) := by
    have hq := q.count
    rw [Fin.sum_univ_two] at hq
    simp [doubleWeight,signRate,rising,show q.seen 0 = 0 by omega,show q.seen 1 = 0 by omega]
  unfold Table at h
  simpa only [he] using h

end FQHEResearch.OrbitalWindow.Mark
