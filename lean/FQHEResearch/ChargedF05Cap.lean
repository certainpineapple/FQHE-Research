import FQHEResearch.ChargedF05Skew
import FQHEResearch.ChargedF05Minimum

/-! The degree argument after W.5. Truncating the one-body orbitals
is injective on the full subspace of homogeneous vectors whose
one-particle slices belong to the disk image, not only on that image. -/

open MvPolynomial Equiv
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA08Occupation JainA05Alternant

variable {n p t ℓ : ℕ} {f : P (n+1)}

theorem orbital_cap (hp : 1 ≤ p) (he : Even p) (hs : Statistics p f)
    (hg : IsHomogeneous f t) (hc : ∀ d, firstCoeff d f ∈ U n p)
    (hℓ : t+1 ≤ ℓ + base p (n+1)) (a : Exp (n+1)) (ha : coeff a f ≠ 0)
    (i : Fin (n+2)) : a i < ℓ := by
  have hfirst (b : Exp (n+1)) (hb : coeff b f ≠ 0) : b 0 < ℓ := by
    have hd : b.degree = t := (congrFun Finsupp.degree_eq_weight_one b).trans (hg hb)
    rw [first_coeff] at hb
    have h := disk_minimum hp (hc (b 0)) _ hb
    rw [tail_degree] at hd
    omega
  by_cases hi : i = 0
  · rw [hi]; exact hfirst _ ha
  rw [swap_coeff hp he hs a hi,neg_ne_zero] at ha
  have h := hfirst _ ha
  have heq := Finsupp.mapDomain_apply (swap i (0 : Fin (n+2))).injective a i
  rw [swap_apply_left] at heq
  rwa [heq] at h

theorem window_injective {g : P n} (f : P n)
    (hf : ∀ a, coeff a f ≠ 0 → ∀ i, a i < ℓ)
    (hg : ∀ a, coeff a g ≠ 0 → ∀ i, a i < ℓ)
    (hw : window ℓ f = window ℓ g) : f = g := by
  ext a
  by_cases h : ∀ i, a i < ℓ
  · let x (i) : Fin ℓ := ⟨a i,h i⟩
    have he : labels x = a := Finsupp.ext fun _ => rfl
    have hh : coeff (labels x) f = coeff (labels x) g := congrFun hw x
    rwa [he] at hh
  · rw [show coeff a f = 0 from by_contra fun hz => h (hf a hz),
        show coeff a g = 0 from by_contra fun hz => h (hg a hz)]

theorem window_component {g : P n} (f : P n)
    (hg : IsHomogeneous g t) (hw : window ℓ f = window ℓ g) :
    window ℓ (homogeneousComponent t f) = window ℓ g := by
  funext x
  have he : coeff (labels x) f = coeff (labels x) g := congrFun hw x
  change coeff (labels x) (homogeneousComponent t f) = coeff (labels x) g
  rw [coeff_homogeneousComponent,he]
  split_ifs with h
  · rfl
  · symm
    by_contra hn
    exact h
      ((congrFun Finsupp.degree_eq_weight_one _).trans (hg hn))

theorem window_mem_iff (hp : 1 ≤ p) (he : Even p) (hs : Statistics p f)
    (hg : IsHomogeneous f t) (hc : ∀ d, firstCoeff d f ∈ U n p)
    (hℓ : t+1 ≤ ℓ + base p (n+1)) :
    window ℓ f ∈ disk p ℓ (n+2) ↔ f ∈ U (n+1) p := by
  refine ⟨?_,fun h => ⟨f,h,rfl⟩⟩
  rintro ⟨g,hg',hw⟩
  obtain ⟨hU,hG⟩ := component_U t hp hg'
  have h := window_injective _ (orbital_cap hp he (U_statistics hp hU) hG
    (firstCoeff_mem hp hU) hℓ) (orbital_cap hp he hs hg hc hℓ) (window_component g hg hw)
  rwa [← h]

end FQHEResearch.OrbitalWindow
