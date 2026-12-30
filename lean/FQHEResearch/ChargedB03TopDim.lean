import FQHEResearch.ChargedB03Top

/-! Counting the marked coefficients. Unmarked exponents are binary,
so their orbit is determined by the number of ones. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RestrictionOrbit

variable {k : ℕ} {i : Fin k}

abbrev Powers (k : ℕ) := Fin k →₀ ℕ

def Allowed (i : Fin k) (d : Powers k) : Prop :=
  ∀ j, d j ≤ if j = i then 2 else 1

def mask (i : Fin k) (d : Powers k) (j : Fin k) := if j = i then 2 else d j

def multiplicity (i : Fin k) (d : Powers k) (v : ℕ) :=
  (Finset.univ.filter (fun j => mask i d j = v)).card

variable {d e : Powers k}

theorem Allowed.two (hd : Allowed i d) (j : Fin k) : mask i d j = 2 ↔ j = i := by
  by_cases h : j = i
  · simp [h,mask]
  have he : d j ≤ 1 := by simpa [h] using hd j
  simp [mask,h,show d j ≠ 2 by omega]

theorem Allowed.count (hd : Allowed i d) :
    multiplicity i d 0 + multiplicity i d 1 + 1 = k := by
  have he : (∑ j : Fin k, if j = i then 1 else 0) = 1 := by simp
  unfold multiplicity
  rw [← he,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [show k = ∑ _ : Fin k, (1 : ℕ) by simp]
  apply Finset.sum_congr rfl
  intro j _
  have hj := hd j
  unfold mask
  by_cases h : j = i
  · simp [h]
  rw [if_neg h] at hj
  simp only [if_neg h]
  split_ifs <;> omega

theorem Allowed.perm (hd : Allowed i d) (he : Allowed i e)
    (hi : d i = e i) (h1 : multiplicity i d 1 = multiplicity i e 1) :
    ∃ σ : Equiv.Perm (Fin k), σ i = i ∧ Finsupp.mapDomain σ d = e := by
  have hcard (v : ℕ) : Fintype.card {j // mask i d j = v} =
      Fintype.card {j // mask i e j = v} := by
    simp only [Fintype.card_subtype]
    change multiplicity i d v = multiplicity i e v
    by_cases h : v = 0
    · subst v; have := hd.count; have := he.count; omega
    by_cases h' : v = 1
    · exact h' ▸ h1
    unfold multiplicity
    congr 1
    apply Finset.filter_congr
    intro j _
    by_cases hj : j = i
    · simp [mask,hj]
    have hD : d j ≤ 1 := by simpa [hj] using hd j
    have hE : e j ≤ 1 := by simpa [hj] using he j
    simp [mask,hj,show d j ≠ v by omega,show e j ≠ v by omega]
  let σ := fiberPermutation (mask i d) (mask i e) hcard
  have hs (j) : mask i e (σ j) = mask i d j :=
    congrFun (fiberPermutation_commutes _ _ hcard) j
  have hσ := (he.two (σ i)).mp ((hs i).trans ((hd.two i).mpr rfl))
  refine ⟨σ,hσ,?_⟩
  ext j
  obtain ⟨l,rfl⟩ := σ.surjective j
  rw [Finsupp.mapDomain_apply σ.injective]
  by_cases hl : l = i
  · rw [hl,hσ,hi]
  have hn : σ l ≠ i := fun h => hl (σ.injective (h.trans hσ.symm))
  simpa [mask,hl,hn] using (hs l).symm

noncomputable def representative (i : Fin k) (r : Fin 3 × Fin k) : Powers k := by
  classical
  exact if h : ∃ d, Allowed i d ∧ d i = r.1.val ∧ multiplicity i d 1 = r.2.val then
    h.choose else 0

noncomputable def readTop (i : Fin k) : topSpace i →ₗ[ℂ] (Fin 3 × Fin k → ℂ) :=
  LinearMap.pi fun r => (lcoeff ℂ (representative i r)).comp (topSpace i).subtype

theorem readTop_injective (i : Fin k) : Function.Injective (readTop i) := by
  apply (injective_iff_map_eq_zero _).2
  intro D hz
  apply Subtype.ext
  change D.val = 0
  ext d
  rw [coeff_zero]
  by_contra hn
  have hd : Allowed i d := fun j =>
    (monomial_le_degreeOf j (mem_support_iff.mpr hn)).trans (D.prop.1 j)
  have h2 : d i ≤ 2 := by simpa using hd i
  have hc := hd.count
  let r : Fin 3 × Fin k := (⟨d i,by omega⟩,⟨multiplicity i d 1,by omega⟩)
  have hx : ∃ e, Allowed i e ∧ e i = r.1.val ∧ multiplicity i e 1 = r.2.val := ⟨d,hd,rfl,rfl⟩
  have hz' : coeff (representative i r) D.val = 0 := congrFun hz r
  rw [representative,dif_pos hx] at hz'
  obtain ⟨σ,hσ,hs⟩ := hd.perm hx.choose_spec.1 hx.choose_spec.2.1.symm hx.choose_spec.2.2.symm
  have he := coeff_rename_mapDomain _ σ.injective D.val d
  rw [hs,D.prop.2 σ hσ,hz'] at he
  exact hn he.symm

noncomputable instance topFinite (i : Fin k) : Module.Finite ℂ (topSpace i) :=
  Module.Finite.of_injective _ (readTop_injective i)

theorem top_dimension (i : Fin k) : Module.finrank ℂ (topSpace i) ≤ 3*k := by
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective (readTop_injective i)

end FQHEResearch.SingleHole
