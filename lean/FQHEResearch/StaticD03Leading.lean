import FQHEResearch.StaticD03WordWave

/-! Triangularity of the two-level change of basis. At maximal
bar degree a product contains a unique leading monomial. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {s : ℕ}

def profile (u : Word s) : Pattern s := fun i => (u i).1

def powersOf (u : Word s) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).2

theorem powersOf_apply (u : Word s) (i : Fin s) : powersOf u i = (u i).2 := by
  simp [powersOf]

theorem profile_perm (u : Word s) (σ : Equiv.Perm (Fin s)) :
    bars (profile (u ∘ σ)) = bars (profile u) :=
  Equiv.sum_comp σ (fun i => if (u i).1 then (1:ℕ) else 0)

theorem leading_product (u : Word s) :
    productWave u (profile u) = MvPolynomial.monomial (powersOf u) 1 := by
  rw [← prod_X_pow_eq_monomial]
  symm
  refine (Finset.prod_subset (Finset.subset_univ _) ?_).trans ?_
  · intro i _ hi
    rw [show powersOf u i = 0 from not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi), pow_zero]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [powersOf_apply]
  unfold profile
  cases h : (u i).1 <;> simp [atom, top, c, coeff, powers, side, h]

theorem leading_profile (u v : Word s) (h : bars (profile u) ≤ bars (profile v))
    (hn : productWave u (profile v) ≠ 0) : profile u = profile v := by
  have he (i : Fin s) : (if profile v i then 1 else 0) ≤
      (if profile u i then 1 else 0 : ℕ) := by
    cases hv : profile v i <;> cases hu : profile u i <;> try decide
    exfalso
    apply hn
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    change (u i).1 = false at hu
    simp [hv, atom, c, side, coeff, hu]
  funext i
  by_contra hi
  have hlt : (if profile v i then 1 else 0) < (if profile u i then 1 else 0 : ℕ) := by
    have ht := he i
    cases hu : profile u i <;> cases hv : profile v i <;> simp [hu, hv] at ht hi ⊢
  exact not_lt_of_ge h (Finset.sum_lt_sum (fun j _ => he j) ⟨i, Finset.mem_univ _, hlt⟩)

theorem leading_coeff (u v : Word s) (h : bars (profile u) ≤ bars (profile v)) :
    MvPolynomial.coeff (powersOf v) (productWave u (profile v)) =
      if u = v then (1 : ℂ) else 0 := by
  split_ifs with he
  · subst u
    simp [leading_product]
  by_cases hz : productWave u (profile v) = 0
  · simp [hz]
  have hp := leading_profile u v h hz
  have hne : powersOf u ≠ powersOf v := by
    intro H
    apply he
    funext i
    refine Prod.ext (congrFun hp i) ?_
    rw [← powersOf_apply, ← powersOf_apply v, H]
  rw [← hp, leading_product, coeff_monomial, if_neg hne]

end
end FQHEResearch.StaticD03.Chart

/-! Independence of distinct occupation orbits. Stabilizers are allowed
provided they act trivially, in particular at bosonic statistics. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {s l : ℕ} {ι : Type} [Fintype ι] {u : ι → Word s}

def Separated (l : ℕ) (u : ι → Word s) : Prop :=
  ∀ i j (σ : Equiv.Perm (Fin s)), u i ∘ σ = u j → i = j ∧ exchange (l+1) σ = 1

theorem wave_sub (p : ℕ) (u : ι → Word s) (x y : ι → ℝ) :
    wave p u (x-y) = wave p u x - wave p u y := by
  funext b
  simp only [wave, superpose, signed, Pi.sub_apply, sub_mul, map_sub, Finset.sum_sub_distrib]

theorem read_leading (h : Separated l u) (x : ι → ℝ) (j : ι)
    (hj : ∀ i, x i ≠ 0 → bars (profile (u i)) ≤ bars (profile (u j))) :
    MvPolynomial.coeff (powersOf (u j)) (wave (l+1) u x (profile (u j))) =
      ∑ σ : Equiv.Perm (Fin s), if u j ∘ σ = u j then (x j : ℂ) else 0 := by
  simp only [wave, superpose, Fintype.sum_prod_type, coeff_sum, scalar, RingHom.comp_apply,
    coeff_C_mul, signed, assign, Complex.ofRealHom_eq_coe]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [leading_coeff _ _ (profile_perm _ _).le]
    split_ifs with he
    · simp [(h _ _ _ he).2]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hz : x i = 0
    · simp [hz]
    have hn : u i ∘ σ ≠ u j := fun he => hi (h _ _ _ he).1
    rw [leading_coeff _ _ ((profile_perm _ _).le.trans (hj i hz)), if_neg hn, mul_zero]

theorem independent (h : Separated l u) : Function.Injective (wave (l+1) u) := by
  classical
  intro x y he
  have hz : wave (l+1) u (x-y) = 0 := by rw [wave_sub, he, sub_self]
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  let I := Finset.univ.filter fun i => (x-y) i ≠ 0
  have hI : I.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, sub_ne_zero.mpr hi⟩⟩
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image I (fun r => bars (profile (u r))) hI
  have H := read_leading h (x-y) j fun r hr => hm r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  rw [hz, Pi.zero_apply, coeff_zero, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at H
  have hp : 0 < (Finset.univ.filter (fun σ : Equiv.Perm (Fin s) => u j ∘ σ = u j)).card :=
    Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
    (Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hj).2) H.symm

end
end FQHEResearch.StaticD03.Chart