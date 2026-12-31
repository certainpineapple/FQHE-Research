import FQHEResearch.JainK01Change

/-! Appendix A2. Row operations on the three smallest displacements.
All formulas hold before truncation of output exponents. -/

namespace FQHEResearch.JainK01Edge
open FQHEResearch
open JainK01Rows JainK01Sphere JainK01Change JainK01Witness
open JainK01Exact JainK01Numbers JainK01Expansion

noncomputable def proj (M : ℕ) (l : Label) := shift l.1 (projected M l.2)

noncomputable def edge (M : ℕ) : Fin 6 → Row := proj M ∘ label ∘ select sixRows 6

theorem neg_two (M : ℕ) : proj M (0,2) = ordinary (0,2) := by
  funext b x
  norm_num [proj,shift,projected,weight,ordinary,fall]
  split
  · subst b
    push_cast
    ring
  · rfl

theorem neg_one (M : ℕ) (U : Submodule ℂ Row)
    (h₁ : proj M (0,1) ∈ U) (h₂ : proj M (1,2) ∈ U) :
    ordinary (0,1) ∈ U ∧ ordinary (1,2) ∈ U := by
  have e₁ : ((M : ℂ)+3) • ordinary (0,1) = proj M (0,1) + proj M (1,2) := by
    funext b x
    norm_num [proj,shift,projected,weight,ordinary,fall,show x+2=b+1 ↔ x+1=b by omega]
    split
    · subst b
      push_cast
      ring
    · ring
  have m₁ : ordinary (0,1) ∈ U := remove_scalar (c:=(M : ℂ)+3)
    (by exact_mod_cast (show M+3 ≠ 0 by omega)) (e₁.symm ▸ U.add_mem h₁ h₂)
  have e₂ : ordinary (1,2) = proj M (1,2) - (2 : ℂ) • ordinary (0,1) := by
    funext b x
    norm_num [proj,shift,projected,weight,ordinary,fall,show x+2=b+1 ↔ x+1=b by omega]
    split
    · subst b
      push_cast
      ring
    · ring
  exact ⟨m₁, e₂.symm ▸ U.sub_mem h₂ (U.smul_mem 2 m₁)⟩

theorem zero_block (M : ℕ) (U : Submodule ℂ Row)
    (h₀ : proj M (0,0) ∈ U) (h₁ : proj M (1,1) ∈ U) (h₂ : proj M (2,2) ∈ U) :
    ordinary (0,0) ∈ U ∧ ordinary (1,1) ∈ U ∧ ordinary (2,2) ∈ U := by
  have e₀ : (((M : ℂ)+2)*(M+3)) • ordinary (0,0) =
      proj M (0,0) + (2 : ℂ) • proj M (1,1) + proj M (2,2) := by
    funext b x
    norm_num [proj,shift,projected,weight,ordinary,fall]
    split <;> ring
  have hp : (M : ℂ)+3 ≠ 0 := by exact_mod_cast (show M+3 ≠ 0 by omega)
  have m₀ : ordinary (0,0) ∈ U := remove_scalar (mul_ne_zero
    (by exact_mod_cast (show M+2 ≠ 0 by omega) : (M : ℂ)+2 ≠ 0) hp)
      (e₀.symm ▸ U.add_mem (U.add_mem h₀ (U.smul_mem 2 h₁)) h₂)
  have e₁ : ((M : ℂ)+3) • ordinary (1,1) =
      proj M (1,1) + proj M (2,2) - ((M : ℂ)+3) • ordinary (0,0) := by
    funext b x
    norm_num [proj,shift,projected,weight,ordinary,fall]
    split
    · subst b
      ring
    · ring
  have m₁ : ordinary (1,1) ∈ U := remove_scalar hp
    (e₁.symm ▸ U.sub_mem (U.add_mem h₁ h₂) (U.smul_mem _ m₀))
  have e₂ : ordinary (2,2) =
      proj M (2,2) - (4 : ℂ) • ordinary (1,1) - (2 : ℂ) • ordinary (0,0) := by
    funext b x
    norm_num [proj,shift,projected,weight,ordinary,fall]
    split
    · subst b
      ring
    · ring
  exact ⟨m₀,m₁,e₂.symm ▸ U.sub_mem (U.sub_mem h₂ (U.smul_mem 4 m₁)) (U.smul_mem 2 m₀)⟩

theorem edge_ne (M : ℕ) :
    triple (edge M) Fin.val Fin.val (select firstSix 6) ≠ 0 := by
  apply span_ne (N:=5) _ _ _ _ (ne_of_eq_of_ne six (by norm_num))
  let U := Submodule.span ℂ (Set.range (edge M))
  have h (i : Fin 6) : edge M i ∈ U := Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨ha,hb⟩ := neg_one M U (h 1) (h 2)
  obtain ⟨hc,hd,he⟩ := zero_block M U (h 3) (h 4) (h 5)
  intro i
  fin_cases i
  · change ordinary (0,2) ∈ U
    rw [← neg_two M]
    exact h 0
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

end FQHEResearch.JainK01Edge
