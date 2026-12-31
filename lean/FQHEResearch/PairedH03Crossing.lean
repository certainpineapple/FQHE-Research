import FQHEResearch.PairedH03Jet
import FQHEResearch.PairedH03Seed

/-! Local color constraints when the double-pair restriction is nonzero. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal PairedH01
variable {N a c : ℕ} {e : Fin (N+1) ≃ PairVar a c} {ρ : Fin (N+1) → Fin (N+1)}

theorem split_pair (h : rename ρ (core e) ≠ 0)
    {u v w : Fin (N+1)} (hne : u ≠ v) (hu : ρ u = w) (hv : ρ v = w) :
    (u ∈ LeftGroup e ∧ v ∈ (LeftGroup e)ᶜ) ∨
    (v ∈ LeftGroup e ∧ u ∈ (LeftGroup e)ᶜ) := by
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  rw [core,map_mul,map_pow,mul_ne_zero_iff,pow_ne_zero_iff (by decide : 3 ≠ 0),
    square_nonzero,square_nonzero] at h
  by_cases h₁ : u ∈ LeftGroup e
  · exact Or.inl ⟨h₁,mem_compl.mpr fun h₂ => hne (h.1 h₁ h₂ (hu.trans hv.symm))⟩
  · have h₃ := mem_compl.mpr h₁
    exact Or.inr ⟨Classical.byContradiction fun h₂ => hne (h.2 h₃ (mem_compl.mpr h₂) (hu.trans hv.symm)),h₃⟩

theorem pair_sites {r : Sites N} (h : rename ρ (core e) ≠ 0) {i j k : Fin 6}
    (hne : i ≠ j) (hi : ρ (r i) = r k) (hj : ρ (r j) = r k) :
    (∃ u ∈ cluster r ∩ LeftGroup e, ρ u = r k) ∧
    (∃ v ∈ (LeftGroup e)ᶜ, ρ v = r k) := by
  rcases split_pair h (r.injective.ne hne) hi hj with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨⟨_,mem_inter.mpr ⟨site_mem r i,u⟩,hi⟩,_,v,hj⟩
  · exact ⟨⟨_,mem_inter.mpr ⟨site_mem r j,u⟩,hj⟩,_,v,hi⟩

theorem four_divides {I : Finset (Fin (N+1))} {i j x y : Fin (N+1)}
    (hi : i ∈ I) (hj : j ∈ I) (hx : x ∈ I) (hy : y ∈ I)
    (hij : i ≠ j) (hix : i ≠ x) (hiy : i ≠ y) (hjx : j ≠ x) (hjy : j ≠ y) (hxy : x ≠ y) :
    (X j-X i)^2 * (X x-X i)^2 * (X x-X j)^2 * (X y-X i)^2 * (X y-X j)^2 * (X y-X x)^2 ∣
      squareDelta I := by
  refine dvd_trans ?_ (squareDelta_subset (I:={i,j,x,y}) (J:=I) (by simp [Finset.insert_subset_iff,hi,hj,hx,hy]))
  rw [squareDelta_insert _ _ (by simp [hij,hix,hiy]),squareDelta_insert _ _ (by simp [hjx,hjy]),
    squareDelta_insert _ _ (by simp [hxy]),show squareDelta {y} = 1 by simp [squareDelta]]
  simp only [prod_insert (show j ∉ ({x,y} : Finset _) by simp [hjx,hjy]),
    prod_insert (show x ∉ ({y} : Finset _) by simp [hxy]),prod_singleton,mul_one]
  apply dvd_of_eq
  ac_rfl

end FQHEResearch.PairedH03
