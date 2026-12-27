import FQHEResearch.JainA05SingleLiftImage

/-! A symmetric orbit of three singleton exponents is an explicit
inclusion-exclusion polynomial in power sums. Equal exponents need
no separate cases, since the orbit is summed with multiplicities. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05SingleLift

private theorem perm_sum (f : Fin 3 → Fin 3 → Fin 3 → Chart) :
    ∑ σ : Perm (Fin 3), f (σ 0) (σ 1) (σ 2) =
    ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0 := by
  let S := Finset.univ.filter (fun t : Fin 3 × Fin 3 × Fin 3 =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  suffices ∑ σ : Perm (Fin 3), f (σ 0) (σ 1) (σ 2) =
      ∑ t ∈ S, f t.1 t.2.1 t.2.2 by
    rw [this]
    simp only [S,Finset.sum_filter,Fintype.sum_prod_type]
  refine Finset.sum_bij (fun σ _ => (σ 0,σ 1,σ 2)) ?_ ?_ ?_ (by intros; rfl)
  · intro σ _
    simp [S]
  · intro σ _ τ _ h
    obtain ⟨h₀,h₁,h₂⟩ : σ 0 = τ 0 ∧ σ 1 = τ 1 ∧ σ 2 = τ 2 := by simpa using h
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  · rintro ⟨i,j,k⟩ ht
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and] at ht
    obtain ⟨h₁,h₂,h₃⟩ := ht
    have hin : Function.Injective ![i,j,k] := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
    exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin),
      Finset.mem_univ _,rfl⟩

noncomputable def orbit (a b c : ℕ) : Chart :=
  ∑ σ : Perm (Fin 3), y (σ 0)^a * (y (σ 1)^b * y (σ 2)^c)

theorem orbit_power (a b c : ℕ) : orbit a b c =
    powerSum a*(powerSum b*powerSum c) - powerSum (a+b)*powerSum c -
    powerSum (a+c)*powerSum b - powerSum (b+c)*powerSum a +
    (powerSum (a+b+c) + powerSum (a+b+c)) := by
  rw [orbit,perm_sum (fun i j k => y i^a * (y j^b * y k^c))]
  norm_num [powerSum,Fin.sum_univ_succ,pow_add]
  simp [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide]
  ring

theorem orbit_shifted {p : ℕ} (hp : 1 ≤ p) (a b c k : ℕ) :
    orbit a b c * center^k ∈ shifted p := by
  have h := shifted_center hp k
  rw [orbit_power]
  simp only [add_mul,sub_mul,mul_assoc]
  apply (shifted p).add_mem
  · apply (shifted p).sub_mem
    · apply (shifted p).sub_mem
      · apply (shifted p).sub_mem
        · exact shifted_power hp _ (shifted_power hp _ (shifted_power hp _ h))
        · exact shifted_power hp _ (shifted_power hp _ h)
      · exact shifted_power hp _ (shifted_power hp _ h)
    · exact shifted_power hp _ (shifted_power hp _ h)
  · exact (shifted p).add_mem (shifted_power hp _ h) (shifted_power hp _ h)

end FQHEResearch.JainA05SingleLift