import FQHEResearch.JainK01Chain

/-! Appendix A2. Inverting the sphere interchanges the two end
blocks. The two reflected Vandermonde orderings have equal signs. -/

open Equiv
namespace FQHEResearch.JainK01Mirror
open FQHEResearch
open JainK01Rows JainK01Sphere JainK01Tensor JainK01Expansion JainK01Edge
open JainK01Blocks JainK01Chain JainA08Orbit

variable {t n M u : ℕ}

theorem pair_order (R : Fin t → MatrixRow) (a x : Fin t → ℕ) (τ : Order t) :
    triple R a a x = triple R (a ∘ τ) (a ∘ τ) x := by
  rw [triple,triple]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft τ),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [Equiv.coe_mulLeft,character_mul,Perm.mul_apply,Function.comp_apply]
  rw [← mul_assoc,mul_mul_mul_comm,character_square,one_mul,mul_assoc]

def mirror (n : ℕ) (l : Label) : Label :=
  (n-1-l.1, ⟨2-l.2.val,by omega⟩)

theorem weight_mirror (r : Fin 3) (x : ℕ) (hx : x ≤ M) :
    weight M (⟨2-r.val,by omega⟩ : Fin 3) ((M-x : ℕ) : ℂ) = weight M r x := by
  rw [Nat.cast_sub hx]
  fin_cases r <;> norm_num [weight] <;> ring

theorem row_mirror (hn : 4 ≤ n) (hM : M = 7*n-5) (hu : u = 3*n-6)
    (l : Label) (hl : l.1 < n) (x : ℕ) (hx : x ≤ M) (i j : Fin 6) :
    proj M (mirror n l) (steps u (Fin.revPerm i) + steps u (Fin.revPerm j)) (M-x) =
      proj M l (i.val+j.val) x := by
  have hi : (Fin.revPerm i).val = 6-1-i.val := by fin_cases i <;> rfl
  have hj : (Fin.revPerm j).val = 6-1-j.val := by fin_cases j <;> rfl
  simp only [proj,shift,projected,LinearMap.coe_mk,AddHom.coe_mk,mirror,steps,hi,hj,
    weight_mirror l.2 x hx]
  split_ifs <;> first | rfl | omega

theorem triple_mirror (hn : 4 ≤ n) (hM : M = 7*n-5) (hu : u = 3*n-6)
    (l : Fin 6 → Label) (hl : ∀ i, (l i).1 < n) (x : Fin 6 → ℕ) (hx : ∀ i, x i ≤ M) :
    triple (proj M ∘ mirror n ∘ l) (steps u) (steps u) (fun i => M-x i) =
      triple (proj M ∘ l) Fin.val Fin.val x := by
  rw [pair_order _ _ _ Fin.revPerm,triple,triple]
  simp only [Function.comp_apply,row_mirror hn hM hu _ (hl _) _ (hx _)]

end FQHEResearch.JainK01Mirror
