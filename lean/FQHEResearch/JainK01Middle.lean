import FQHEResearch.JainK01Chain

/-! Appendix A2. A full interior displacement has three projected
rows. The extreme outputs freeze both Vandermonde permutations,
leaving a three-by-three determinant. -/

open Equiv
namespace FQHEResearch.JainK01Middle
open FQHEResearch
open JainK01Rows JainK01Sphere JainK01Expansion JainK01Edge
open JainK01Blocks JainK01Saturation JainK01Chain JainA08Orbit

def lab (d : ℕ) (r : Fin 3) : Label := (d+r.val,r)
def out (u d : ℕ) (i : Fin 3) := (u+u+d) + 2*i.val

noncomputable def block (M u d : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun r i => weight M r (out u d i)

theorem det_block (M u d : ℕ) :
    (block M u d).det = 16 * ((M : ℂ)+2) * (M+3)^2 := by
  rw [Matrix.det_fin_three]
  simp only [block,out]
  generalize u+u+d=z
  norm_num [weight]
  ring

theorem fixed (π : Order 3) (h₀ : (π 0).val = 0) (h₂ : (π 2).val = 2) : π = 1 := by
  have ha : π 0 = 0 := Fin.ext h₀
  have hb : π 2 = 2 := Fin.ext h₂
  apply Equiv.ext
  intro i
  fin_cases i
  · exact ha
  · have h : π 1 ≠ 0 := ha ▸ π.injective.ne (by decide : (1 : Fin 3) ≠ 0)
    have g : π 1 ≠ 2 := hb ▸ π.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    change π 1 = 1
    omega
  · exact hb

theorem pinned (M u d : ℕ) (σ π ρ : Order 3)
    (h : (∏ i, proj M (lab d (σ i)) (steps u (π i) + steps u (ρ i)) (out u d i)) ≠ 0) :
    π = 1 ∧ ρ = 1 := by
  have he (i : Fin 3) : (π i).val + (ρ i).val = 2*i.val := by
    have h' := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
    simp only [proj,shift,projected,LinearMap.coe_mk,AddHom.coe_mk,lab,out,steps] at h'
    split at h' <;> first | omega | contradiction
  have h₀ : (π 0).val + (ρ 0).val = 0 := he 0
  have h₂ : (π 2).val + (ρ 2).val = 4 := he 2
  exact ⟨fixed π (by omega) (by omega),fixed ρ (by omega) (by omega)⟩

theorem value (M u d : ℕ) :
    triple (proj M ∘ lab d) (steps u) (steps u) (out u d) = (block M u d).det := by
  rw [triple,Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (1 : Order 3)]
  · rw [Finset.sum_eq_single (1 : Order 3)]
    · simp only [character,show 2-1 = 1 from rfl,pow_one,map_one,Units.val_one,Int.cast_one,
        one_mul,Perm.one_apply,Function.comp_apply]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [proj,lab,shift,projected,LinearMap.coe_mk,AddHom.coe_mk,block]
      rw [if_pos (by unfold out steps; omega)]
    · intro ρ _ hρ
      exact mul_eq_zero_of_right _ (Classical.byContradiction fun hn =>
        hρ (pinned M u d σ 1 ρ hn).2)
    · simp
  · intro π _ hπ
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ρ _ => ?_)
    exact mul_eq_zero_of_right _ (Classical.byContradiction fun hn =>
      hπ (pinned M u d σ π ρ hn).1)
  · simp

theorem middle {n d : ℕ} (M u : ℕ) (h : d+2 < n) :
    Piece n M u 3 d d := by
  refine ⟨lab d,out u d,fun i => by unfold lab; dsimp; omega,?_,?_⟩
  · intro i
    simp [lab,disp]
  rw [value,det_block]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (show M+2 ≠ 0 by omega)))
    (pow_ne_zero _ (by exact_mod_cast (show M+3 ≠ 0 by omega)))

end FQHEResearch.JainK01Middle
