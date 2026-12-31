import FQHEResearch.StaticD04ChartCenterMoment
import FQHEResearch.StaticD04ChartWordHolCoeff

/-! Exact spectator-factorized Gaussian mixed moment, including
orthogonality of unequal spectator powers and the repeated centre's
factor two. No integration of spectator cyclotron coordinates. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 MvPolynomial MeasureTheory
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

private theorem mass_center_add {i : Fin s} (m : Index s) (hm : m i=0)
    (a : ℕ) : mass (Finsupp.single i a+m) = (a.factorial:ℝ)*mass m := by
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j=>(Nat.factorial (m j):ℝ)) (Finset.mem_univ i)]
  have h : ∏ j∈Finset.univ.erase i,
        (Nat.factorial ((Finsupp.single i a+m) j):ℝ) =
      ∏ j∈Finset.univ.erase i,(Nat.factorial (m j):ℝ) := by
    refine Finset.prod_congr rfl fun j hj=>?_
    simp [(Finset.mem_erase.mp hj).1,Ne.symm (Finset.mem_erase.mp hj).1]
  rw [h]
  simp [hm]

private theorem center_indices_eq {i : Fin s} {m n : Index s}
    (hm : m i=0) (hn : n i=0) (a b : ℕ) :
    Finsupp.single i a+m=Finsupp.single i b+n ↔ a=b ∧ m=n := by
  constructor
  · intro h
    have hab : a=b := by
      simpa [hm,hn] using congrArg (fun x : Index s=>x i) h
    subst b
    exact ⟨rfl,add_left_cancel h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem chart_center_spectator_moment (i : Fin s)
    (w v : StaticD03.Chart.Powers) (m n : Index s)
    (hm : m i=0) (hn : n i=0) :
    guidingBracket (chartCenterValue i w (monomial m 1))
      (chartCenterValue i v (monomial n 1)) =
      if m=n then (2:ℂ)*(StaticD03.Chart.gaussian w v:ℂ)*(mass m:ℂ) else 0 := by
  rw [chart_center_bracket,X_pow_eq_monomial,X_pow_eq_monomial,
    monomial_mul,monomial_mul]
  simp only [one_mul]
  rw [inner_monomial,coeff_monomial]
  by_cases hmn : m=n
  · subst n
    rw [if_pos rfl]
    by_cases hab : w.z+v.bar=v.z+w.bar
    · rw [if_pos ((center_indices_eq hm hm _ _).2 ⟨hab.symm,rfl⟩),mass_center_add _ hm]
      have hsum : w.z+w.bar+v.z+v.bar=2*(w.z+v.bar) := by omega
      have hr : (pairRoot:ℂ)^2=1/2 := by
        rw [← Complex.ofReal_pow,pair_root_sq]; push_cast; rfl
      rw [hsum,pow_mul,hr]
      simp [StaticD03.Chart.gaussian,show w.z+v.bar=w.bar+v.z by omega,
        pow_succ,div_pow]
      <;> ring
    · rw [if_neg (fun h=>hab ((center_indices_eq hm hm _ _).1 h).1.symm)]
      simp [StaticD03.Chart.gaussian,show w.z+v.bar≠w.bar+v.z by omega]
  · rw [if_neg hmn,if_neg (fun h=>hmn ((center_indices_eq hn hm _ _).1 h).2.symm)]
    simp

end
end FQHEResearch.StaticD05.Sector
