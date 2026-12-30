import FQHEResearch.ChargedB06Chart

/-! Both directions of the coefficient description. The degree and
cluster restrictions here are inequalities on every subset of slots. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D : ℕ}

structure Leading (f D : ℕ) (v : P n) : Prop where
  sym : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ v = v
  support : ∀ a : Fin (n+1) →₀ ℕ, coeff a v ≠ 0 → Allowed f D 0 1 0 D a
  raise : (∑ i, chargedPartial i v) = 0

theorem to_chart (hn : n+1 < 16) {c : ℕ → ℂ} (hc : c ∈ highest (n+1) f D) :
    Leading f D (chart n f c) := by
  refine ⟨chart_symmetric hc.1 hn, ?_, (raising_iff hn (chart_coeff hn hc.1) hc.1).mp hc⟩
  intro a ha
  rw [chart_coeff hn hc.1] at ha
  exact (word_mem_labels hn).mp (Classical.byContradiction fun h => ha (hc.1 _ h))

theorem from_chart (hn : n+1 < 16) {v : P n} (hv : Leading f D v) :
    ∃ c ∈ highest (n+1) f D, chart n f c = v := by
  classical
  let S := labels (n+1) f D 0
  have hx : ∀ k ∈ S, ∃ a : Fin (n+1) → ℕ, word a = k := by
    intro k hk
    obtain ⟨a,_,ha⟩ := mem_labels.mp hk
    exact ⟨a,ha⟩
  let c := fun k => if hk : k ∈ S then
      coeff (Finsupp.equivFunOnFinite.symm (hx k hk).choose) v else 0
  have hz (k) (hk : k ∉ S) : c k = 0 := dif_neg hk
  have he (a : Fin (n+1) →₀ ℕ) : coeff a v = c (word a) := by
    by_cases ha : word a ∈ S
    · unfold c
      rw [dif_pos ha]
      obtain ⟨σ,hσ⟩ := word_injective_mod_perm hn (hx _ ha).choose_spec.symm
      have hh := coeff_permute v σ (hx _ ha).choose
      rw [hσ, hv.sym, show Finsupp.equivFunOnFinite.symm (⇑a) = a by ext; rfl] at hh
      exact hh
    · rw [hz _ ha]
      exact not_ne_iff.mp fun h => ha ((word_mem_labels hn).mpr (hv.support a h))
  refine ⟨c, (raising_iff hn he hz).mpr hv.raise, ?_⟩
  ext a
  rw [chart_coeff hn hz, he]

theorem chart_range (hn : n+1 < 16) (v : P n) :
    v ∈ (highest (n+1) f D).map (chart n f) ↔ Leading f D v := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact to_chart hn hc
  · exact from_chart hn

end FQHEResearch.ChargedB06
