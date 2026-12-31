import FQHEResearch.ChargedF05Stack
import FQHEResearch.ChargedF05Size
import FQHEResearch.JainA08RootValue

/-! Two applications of the particle-slice theorem. First recover every
column on the intermediate closed shell. At the inner step only finitely
many grades survive, and no injectivity on the inside is assumed. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA05ProbeSpan
open JainA05CoefficientDegree JainA08RootValue

variable {p k ℓ q m t : ℕ}

theorem middle_column (hp : 2 ≤ p) (hev : Even p) (hk : shellSize p ℓ ≤ k)
    (g : Layout (N (middle p ℓ)+1) m q) (d : Fin q → ℕ) :
    column ℓ g d (physicalNative (middle p ℓ) p) ∈ schmidt k p ℓ m := by
  let r := N (middle p ℓ)
  have h₁ : 1 ≤ p := by omega
  obtain ⟨u,⟨e⟩⟩ := exists_layout (shell_large hk)
  have hg := native_grade (middle p ℓ) p
  rw [native_base _ _ h₁] at hg
  refine recover_column (T:=base p (r+1)+allowance ℓ) hp hev _
    (e:=g) ?_ (physicalNative_U _ _) hg le_rfl d
  intro t ht f hf hft d' hd'
  refine high_to_schmidt h₁ e g ?_ (outer_size hk ht) f hf hft d' hd'
  have hl : allowance ℓ + ℓ ≤ r+1 := (middle_large p ℓ).1
  have hb : 2 ≤ r+1 := by unfold r N; omega
  refine le_trans ?_ (base_growth hp hb)
  have hs : t + ℓ ≤ base p (r+1) + (r+1) := by omega
  exact hs

theorem inner_grade (hp : 2 ≤ p) (hev : Even p) (hk : shellSize p ℓ ≤ k)
    (hm : m+1 ≤ ℓ) (ht : t ≤ ℓ*ℓ) :
    Ugrade m p t ≤ (schmidt k p ℓ (m+1)).comap (window ℓ) := by
  obtain ⟨u,⟨e⟩⟩ := exists_layout (lt_of_le_of_lt hm (middle_large p ℓ).2)
  rw [← physicalNative_slice e (show 1 ≤ p by omega) t (inner_size hm ht)]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,rfl⟩
  change window ℓ (homogeneousComponent t
    (coefficient e d (physicalNative (middle p ℓ) p))) ∈ schmidt k p ℓ (m+1)
  rw [homogeneousComponent_of_mem (coefficient_homogeneous e d (native_grade _ _))]
  split
  · rw [← column_eq]
    exact middle_column hp hev hk e d
  · rw [map_zero]; exact Submodule.zero_mem _

theorem window_high (hm : m+1 ≤ ℓ) (ht : ℓ*ℓ < t) (f : P m) :
    window ℓ (homogeneousComponent t f) = 0 := by
  funext x
  have he : (labels x).degree ≤ ℓ*ℓ := by
    rw [degree_eq_sum]
    have hi (i) (_ : i ∈ Finset.univ) : labels x i ≤ ℓ := (x i).isLt.le
    exact le_trans (by simpa using Finset.sum_le_sum hi : (∑ i, labels x i) ≤ (m+1)*ℓ)
      (Nat.mul_le_mul_right _ hm)
  change coeff (labels x) (homogeneousComponent t f) = 0
  rw [coeff_homogeneousComponent,if_neg (by omega)]

theorem positive_sector (hp : 2 ≤ p) (hev : Even p) (hk : shellSize p ℓ ≤ k)
    (hm : m+1 ≤ ℓ) : disk p ℓ (m+1) ≤ schmidt k p ℓ (m+1) := by
  rintro _ ⟨f,hf,rfl⟩
  rw [← sum_homogeneousComponent f,map_sum]
  apply Submodule.sum_mem
  intro t _
  rcases le_or_gt t (ℓ*ℓ) with ht|ht
  · exact inner_grade hp hev hk hm ht (component_U t (by omega) hf)
  · rw [window_high hm ht]; exact Submodule.zero_mem _

end FQHEResearch.OrbitalWindow
