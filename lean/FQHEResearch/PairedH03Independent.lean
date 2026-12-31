import FQHEResearch.PairedH03Assembly
import FQHEResearch.PairedH03Separation

/-! Read the largest occupied ordinary sector in a purported linear
relation with paired states. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open Module

variable {m : ℕ}

theorem ordinarySum_zero (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0)
    {x : Datum (N+1) j} (hx : ordinarySum N j t x ∈ pairedSpace N j) : x = 0 := by
  classical
  let S : Finset (OrdinaryLabel (N+1) j) := univ.filter fun d => (x d).val ≠ 0
  by_contra hn
  have hs : S.Nonempty := by
    by_contra hem
    apply hn
    funext d
    apply Subtype.ext
    exact Classical.byContradiction fun h => hem ⟨d,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S Subtype.val hs
  have h := population hm hj d.prop
  obtain ⟨E,hE⟩ := ordinary_detect ht h (x d).prop (mem_filter.mp hd).2
  have hz := E.paired hm h hx
  let f := fun l : OrdinaryLabel (N+1) j => ordinaryMap N t _ _ (x l).val
  change testEval E.z E.v (∑ l, f l) = 0 at hz
  rw [← sum_erase_add _ f (mem_univ d),map_add,add_eq_zero_iff_neg_eq] at hz
  change ¬ Polynomial.X^(2*E.L.card+1) ∣ testEval E.z E.v (f d) at hE
  apply hE
  rw [← hz,dvd_neg,map_sum]
  apply Finset.dvd_sum
  intro l hl
  by_cases hq : (x l).val = 0
  · simp [f,hq]
  have he : l.val ≠ d.val := fun he => (mem_erase.mp hl).1 (Subtype.ext he)
  have hlt := lt_of_le_of_ne (hmax l (mem_filter.mpr ⟨mem_univ _,hq⟩)) he
  exact E.lower h (population hm hj l.prop) hlt t (x l).val

theorem ordinarySum_inj (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    Function.Injective (ordinarySum N j t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply ordinarySum_zero hm hj ht
  rw [hx]
  exact Submodule.zero_mem _

theorem regular_disjoint (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    Disjoint (regularSpace N j t) (pairedSpace N j) := by
  apply Submodule.disjoint_def.mpr
  rintro p ⟨x,rfl⟩ hp
  rw [ordinarySum_zero hm hj ht hp,map_zero]

theorem regular_dim (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    finrank ℂ (regularSpace N j t) = count false (N+1) j :=
  (LinearEquiv.ofInjective (ordinarySum N j t) (ordinarySum_inj hm hj ht)).finrank_eq.symm.trans
    (datum_dim hm hj)

end FQHEResearch.PairedH03
