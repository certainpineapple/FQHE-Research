import FQHEResearch.StaticD03LeadingSymmetry

/-! Expansion by descending antiholomorphic degree. Each step removes
every component at the highest remaining degree in parallel. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {n d l : ℕ} {ι : Type} [Fintype ι] {u : ι → Word (n+1)} {F : Wave (n+1)}

def Below (k : ℕ) (F : Wave (n+1)) := ∀ b, k ≤ bars b → F b = 0

def layer (u : ι → Word (n+1)) (F : Wave (n+1)) (k : ℕ) (i : ι) : ℝ :=
  if bars (profile (u i)) = k then (read F (u i)).re / repetitions (u i) else 0

omit [Fintype ι] in
theorem layer_support {i : ι} {k : ℕ} (hi : layer u F k i ≠ 0) :
    bars (profile (u i)) = k := by
  by_contra h
  exact hi (if_neg h)

theorem layer_read (hu : Basis l d u) (hr : RealWave F) (k : ℕ) (i : ι)
    (hi : bars (profile (u i)) = k) :
    read (wave (l+1) u (layer u F k)) (u i) = read F (u i) := by
  rw [read, read_leading hu.separated _ _ (fun _ hj => ((layer_support hj).trans hi.symm).le),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n+1)) =>
      u i ∘ σ = u i)).card = repetitions (u i) := by
    rw [repetitions, Fintype.card_subtype]
  rw [hc, layer, if_pos hi, Complex.ofReal_div, Complex.ofReal_natCast, read_real hr]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (repetitions_pos _).ne')

theorem wave_real (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℝ) :
    RealWave (wave p u x) := by
  intro b
  simp [wave, superpose, productWave, atom, scalar]

theorem layer_below (u : ι → Word (n+1)) (p k : ℕ) (F : Wave (n+1)) :
    Below (k+1) (wave p u (layer u F k)) := by
  intro b hb
  apply Finset.sum_eq_zero
  rintro ⟨i,σ⟩ _
  by_cases hi : layer u F k i = 0
  · simp [signed, hi]
  apply mul_eq_zero_of_right
  by_contra hn
  let v : Word (n+1) := fun i => (b i, 0)
  have h : bars (profile (u i ∘ σ)) = k := (profile_perm _ _).trans (layer_support hi)
  have he := leading_profile (u i ∘ σ) v (h.le.trans ((Nat.le_succ _).trans hb)) hn
  have he' : bars b = k := (congrArg bars he).symm.trans h
  omega

theorem lower_layer (hu : Basis l d u) (hs : Statistics l F)
    (hd : Degree d F) (hr : RealWave F) {k : ℕ} (hk : Below (k+1) F) :
    Below k (F - wave (l+1) u (layer u F k)) := by
  let G := wave (l+1) u (layer u F k)
  have hg : Statistics l (F - G) := by
    intro i j hij b
    rw [Pi.sub_apply, map_sub, hs i j hij, wave_statistics l u _ i j hij,
      Pi.sub_apply, mul_sub]
  have hdeg : Degree d (F - G) := fun b =>
    (hd b).sub (wave_degree (l+1) u hu.degree _ b)
  intro b hb
  by_cases ht : k+1 ≤ bars b
  · rw [Pi.sub_apply, hk _ ht, layer_below _ _ _ _ _ ht, sub_zero]
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := nonzero_word hn
  obtain ⟨i,σ,rfl⟩ := hu.complete w (read_eligible hg hdeg w hw')
  have hi : bars (profile (u i)) = k := by rw [← profile_perm (u i) σ, hw]; omega
  have hp := read_perm hs (u i) σ
  have hq := read_perm (wave_statistics l u (layer u F k)) (u i) σ
  have he' : read F (u i ∘ σ) = read G (u i ∘ σ) := by
    have hm := hp.symm.trans ((layer_read hu hr k i hi).symm.trans hq)
    have hu' : exchange (l+1) σ ≠ 0 := by
      unfold exchange
      exact pow_ne_zero _ (Int.cast_ne_zero.mpr (Units.ne_zero _))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hu') hm
  apply hw'
  rw [read, Pi.sub_apply, coeff_sub]
  exact sub_eq_zero.mpr he'

end
end FQHEResearch.StaticD03.Chart