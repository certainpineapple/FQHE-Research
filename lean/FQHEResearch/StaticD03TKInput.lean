import FQHEResearch.StaticD03TKComplete

/-! The LLL inputs are the determinants with consecutive guiding
degrees. Their coefficients in the unnormalized signed basis are one. -/

namespace FQHEResearch.StaticD03.TK
open Plane
noncomputable section

theorem lll_product {s : ℕ} (w : Chart.Word s) (hw : ∀ i, (w i).1 = false)
    (b : Pattern s) : Chart.productWave w b =
      if b = (fun _ => false) then ∏ i, MvPolynomial.X i ^ (w i).2 else 0 := by
  split_ifs with hb
  · subst b
    exact Finset.prod_congr rfl fun i _ => by
      simp [Chart.atom, Chart.top, Chart.c, Chart.coeff, Chart.side, Chart.powers, hw]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have ht : b i = true := Bool.eq_true_of_not_eq_false hi
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [Chart.atom, Chart.c, Chart.coeff, Chart.side, ht, hw]

theorem wave_basis {s r m : ℕ} [NeZero r] (u : Fin r → Chart.Word s)
    (h : Chart.lowest u = {0}) (f : Fin m → Sn s) (a : Fin m → ℤ) (hf : Listing s m f a) :
    Chart.wave 2 u basis = Plane.pure
      (∑ k, Chart.scalar (a k : ℝ) * ∏ i, MvPolynomial.X i ^ (u 0 (f k i)).2) := by
  have hu : ∀ i, (u 0 i).1 = false := show 0 ∈ Chart.lowest u by rw [h]; exact rfl
  funext b
  simp only [Chart.wave, Chart.superpose, Chart.signed, Chart.assign, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _),
    ← Equiv.sum_comp (Equiv.ofBijective f hf.bij)]
  · have he (k) := lll_product (u 0 ∘ f k) (fun i => hu _) b
    simp only [Equiv.ofBijective_apply, he]
    by_cases hb : b = (fun _ => false) <;>
      simp [hb, Plane.pure, basis, hf.character]
  · intro i _ hi
    simp [basis, hi]

theorem south_wave : Chart.wave 2 southWord basis = Plane.pure (delta^1) := by
  rw [wave_basis _ south_low _ _ listing₂]
  have h : southWord 0 = ![(false,0),(false,1)] := by rfl
  apply congrArg Plane.pure
  simp [Fin.sum_univ_two, Fin.prod_univ_two, sign₂, perm₂, h, delta,
    JainDifferencePrime.difference, sub_eq_add_neg]

theorem north_wave : Chart.wave 2 northWord basis = Plane.pure (vandermonde^1) := by
  rw [wave_basis _ north_low _ _ listing₃]
  have h : northWord 0 = ![(false,0),(false,1),(false,2)] := by rfl
  apply congrArg Plane.pure
  simp [Fin.sum_univ_succ, Fin.prod_univ_three, sign₃, perm₃, h,
    Equiv.swap_apply_def, vandermonde, factor, edge, JainDifferencePrime.difference]
  ring

def A : Chart.Sector 1 (3*1) (vandermonde^1) (Fin 19) where
  words := northWord
  basis := north_basis
  input := basis
  low := by rw [north_low]; intro i hi; exact if_neg hi
  visible := by rw [north_low]; exact ⟨0,rfl, by simp [basis]⟩
  polynomial := north_wave

def B : Chart.Sector 1 1 (delta^1) (Fin 6) where
  words := southWord
  basis := south_basis
  input := basis
  low := by rw [south_low]; intro i hi; exact if_neg hi
  visible := by rw [south_low]; exact ⟨0,rfl, by simp [basis]⟩
  polynomial := south_wave

end
end FQHEResearch.StaticD03.TK