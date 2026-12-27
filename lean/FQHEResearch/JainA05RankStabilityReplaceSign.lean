import FQHEResearch.JainA05RankStabilityInversions

/-! Paper I, §11. Sorting a tuple after a single replacement
has exactly the two insertion signs in the exterior matrix. -/

open Equiv Equiv.Perm Function
namespace FQHEResearch.JainA05RankStability.Exterior

variable {m s : ℕ}

private theorem parity_one_slot (σ : Perm (Fin s)) (a : Fin s)
    (h : ∀ b c, b ≠ a → c ≠ a → b < c → σ b < σ c) :
    parity σ = ∏ b ∈ Finset.univ.erase a, invFactor σ a b * invFactor σ b a := by
  have he (b c) (hb : b ≠ a) (hc : c ≠ a) : invFactor σ b c = 1 := by
    rw [invFactor]
    split
    · rename_i hbc
      exact if_neg (not_lt.mpr (h b c hb hc hbc).le)
    · rfl
  rw [parity_inv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      show invFactor σ a a = 1 by simp [invFactor], one_mul]
  · refine Finset.prod_congr rfl fun b hb => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      Finset.prod_eq_one (fun c hc => he b c (Finset.mem_erase.mp hb).1
        (Finset.mem_erase.mp hc).1), mul_one]

theorem parity_replace (S T : BlockRows m s) (a : Fin s) (i : Fin m)
    (hi : i ∉ S.val.erase (inside S a)) (σ : Perm (Fin s))
    (hσ : ∀ b, inside T (σ b) = update (inside S) a i b) :
    parity σ = insertion i (S.val.erase (inside S a)) *
      insertion (inside S a) (S.val.erase (inside S a)) := by
  have h (b c) (hb : b ≠ a) (hc : c ≠ a) (hbc : b < c) : σ b < σ c := by
    rw [← (inside T).lt_iff_lt, hσ, hσ, update_of_ne hb, update_of_ne hc]
    exact (inside S).strictMono hbc
  have he : S.val.erase (inside S a) = (Finset.univ.erase a).map (inside S).toEmbedding := by
    rw [Finset.map_erase, show Finset.univ.map (inside S).toEmbedding = S.val from
      Finset.map_orderEmbOfFin_univ _ S.property]
    rfl
  rw [parity_one_slot σ a h, insertion_formula, insertion_formula, he, Finset.prod_map,
    Finset.prod_map, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b hb => ?_
  have hba := (Finset.mem_erase.mp hb).1
  have hne : inside S b ≠ i := by
    intro hbi
    exact hi (hbi ▸ Finset.mem_erase.mpr ⟨(inside S).injective.ne hba,inside_mem S b⟩)
  have h₁ : σ a < σ b ↔ i < inside S b := by
    rw [← (inside T).lt_iff_lt, hσ, hσ, update_self, update_of_ne hba]
  have h₂ : σ b < σ a ↔ inside S b < i := by
    rw [← (inside T).lt_iff_lt, hσ, hσ, update_self, update_of_ne hba]
  simp only [invFactor, h₁, h₂, RelEmbedding.coe_toEmbedding, (inside S).lt_iff_lt]
  split_ifs <;> first | omega | ring

end FQHEResearch.JainA05RankStability.Exterior
