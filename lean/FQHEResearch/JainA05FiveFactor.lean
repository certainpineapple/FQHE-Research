import FQHEResearch.JainA05FiveJets

/-! Paper I, §10. The ten forced powers in the two-pair chart
and the two generators of the remaining diagonal ideal. -/

open MvPolynomial
namespace FQHEResearch.JainA05FiveFactor
open FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA05FiveJets
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02FiveShiftFactors

noncomputable def x₁ : Ring3 := X (.inl 0)
noncomputable def x₂ : Ring3 := X (.inl 1)
noncomputable def y : Ring3 := X (.inr 0)
noncomputable def δ : Ring3 := x₂-x₁
noncomputable def quad : Ring3 := (y-x₁)*(y-x₂)
noncomputable def lin : Ring3 := 2*y-x₁-x₂

theorem delta_ne : δ ≠ 0 :=
  sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide : (Sum.inl (1:Fin 2) : Index3) ≠ .inl 0))

theorem pair_factor : Eq14GroupedFactor 2 1 = δ^6 * quad^2 := by
  let e : CenterEdge 2 := ⟨(0,1),by decide⟩
  have he : (∏ a : CenterEdge 2,
      ((X (.inl a.val.2) - X (.inl a.val.1)) : Ring3)^6) = δ^6 := by
    rw [Finset.prod_eq_single e]
    · rfl
    · intro a _ ha
      have h := a.prop
      exfalso
      apply ha
      exact Subtype.ext (Prod.ext (Fin.ext (show a.val.1.val=0 by omega))
        (Fin.ext (show a.val.2.val=1 by omega)))
    · simp
  have hz : (∏ a : CenterEdge 1,
      ((X (.inr a.val.2) - X (.inr a.val.1)) : Ring3)^2) = 1 := by
    apply Finset.prod_eq_one
    intro a _
    have := a.prop
    omega
  rw [Eq14GroupedFactor,he,hz,mul_one,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,Fin.prod_univ_one,quad,y,x₁,x₂]
  ring

theorem lastFactor_add (k : ℕ) :
    lastFactor (k+1) = lastFactor k * δ^4 * quad^2 := by
  unfold lastFactor δ quad y x₁ x₂
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add 2,Nat.mul_one,pow_add,pow_add _ (2*k)]
  ring

theorem lastFactor_step {p : ℕ} (hp : 1 ≤ p) :
    δ^2 * lastFactor p = lastFactor (p-1) * Eq14GroupedFactor 2 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
  rw [Nat.succ_sub_one,lastFactor_add,pair_factor]
  ring

@[simp] theorem specialize_x₁ (u v : ℂ) : specialize u v x₁ = C u := by simp [x₁,specialize]
@[simp] theorem specialize_x₂ (u v : ℂ) : specialize u v x₂ = C v := by simp [x₂,specialize]
@[simp] theorem specialize_y (u v : ℂ) : specialize u v y = X 0 := by simp [y,specialize]

theorem specialize_delta (u v : ℂ) : specialize u v δ = C (v-u) := by simp [δ]
theorem specialize_quad (u v : ℂ) : specialize u v quad = W u v := by simp [quad,W]
theorem specialize_lin (u v : ℂ) : specialize u v lin = W' u v := by simp [lin,W',map_ofNat]

end FQHEResearch.JainA05FiveFactor
