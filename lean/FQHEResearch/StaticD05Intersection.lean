import FQHEResearch.StaticD05Lines

/-! Intersect the compatibility ideals on one edge, one cut at a time.
No rank or asymptotic independence assertion enters this step. -/

namespace FQHEResearch.StaticD05.Four
open MvPolynomial StaticD03.Plane JainPrimePowersProduct
noncomputable section

local instance : NoZeroDivisors (P 4) := finiteMvPolynomial_noZeroDivisors ℂ 4
local instance : IsDomain (P 4) :=
  (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩

def product (r : ℕ) (S : Finset (Fin 6)) : P 4 := ∏ i ∈ S, line i ^ r

theorem product_dvd {r : ℕ} {S : Finset (Fin 6)} {x : P 4}
    (h : ∀ i ∈ S, line i ^ r ∣ x) : product r S ∣ x :=
  independent_prime_powers_product S line r x (fun i _ => line_prime i)
    (fun _ _ _ _ hij => line_separate hij) h

theorem line_not_dvd {e : Fin 6} {S : Finset (Fin 6)} (he : e ∉ S) (r : ℕ) :
    ¬line e ∣ product r S := by
  intro h
  obtain ⟨i,hi,hd⟩ := ((line_prime e).dvd_finset_prod_iff (fun i => line i ^ r)).mp h
  exact prime_not_dvd_power _ _ _ (line_prime e)
    (line_separate (show e ≠ i from fun h => he (h.symm ▸ hi))) hd

theorem cut_cancel {e : Fin 6} {t : Fin 7} (he : Inside t e) (r : ℕ)
    {S : Finset (Fin 6)} (hne : e ∉ S) :
    Cancels (restrictLine e (product r (S.filter fun i => ¬Inside t i)))
      (restrictLine e (product r (S.filter (Inside t)))) := by
  simp only [product,map_prod,map_pow]
  have hn (i) (hi : i ∈ S) : e ≠ i := fun h => hne (h.symm ▸ hi)
  apply cancels_prod _ _ (fun i => restrictLine e (line i))
  · exact fun i hi => restrict_prime (hn i (Finset.mem_filter.mp hi).1)
  · intro i hi j hj
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    exact transverse he hi' hj' (hn i hi) (hn j hj)

theorem intersect_cuts {e : Fin 6} {r : ℕ} {b : P 4} {S : Finset (Fin 6)}
    (he : e ∉ S)
    (hl : ∀ t, Inside t e → ∃ y, line e ^ r ∣ b - product r (S.filter (Inside t))*y) :
    ∃ z, line e ^ r ∣ b - product r S*z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ⟨a,ha⟩
    · exact ⟨b,by simp [h,product]⟩
    obtain ⟨t,ht,ha'⟩ := cover e a
    let U := S.filter (Inside t)
    let V := S.filter (fun i => ¬Inside t i)
    have hv : V ⊂ S := by
      refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
      exact (Finset.mem_filter.mp (h ha)).2 ha'
    obtain ⟨x,hx⟩ := ih V hv (fun h => he (hv.1 h)) (by
      intro k hk
      obtain ⟨y,hy⟩ := hl k hk
      have hd : product r (V.filter (Inside k)) ∣ product r (S.filter (Inside k)) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset_filter _ hv.1)
      obtain ⟨z,hz⟩ := hd
      exact ⟨z*y,by rw [hz,mul_assoc] at hy; exact hy⟩)
    obtain ⟨y,hy⟩ := hl t ht
    have hd : line e ^ r ∣ product r V*x-product r U*y := by
      convert dvd_sub hy hx using 1
      dsimp [V,U]; ring
    obtain ⟨z,hz⟩ := cancel_thick (restrictLine e) (restrict_twice e) (restrict_ker e)
      (line_prime e) (line_not_dvd (S := U) (fun h => he (Finset.mem_filter.mp h).1) r)
      (cut_cancel ht r he) r x y hd
    have hprod : product r U * product r V = product r S :=
      Finset.prod_filter_mul_prod_filter_not _ _ _
    refine ⟨z,?_⟩
    rw [← hprod]
    convert dvd_add hx (dvd_mul_of_dvd_right hz (product r V)) using 1
    ring

end
end FQHEResearch.StaticD05.Four
