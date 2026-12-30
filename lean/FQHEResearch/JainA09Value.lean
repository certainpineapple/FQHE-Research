import FQHEResearch.JainA09Graph
import FQHEResearch.JainA09Color

/-! Paper I, §28. Evaluate the specified symmetrization on the
triple diagonal (0,0,0,1,1,1). -/

open MvPolynomial
namespace FQHEResearch.JainA09Value
open FQHEResearch
open JainA09Graph JainA09Color JainA02RelativeIdeal

def bit (A : Slots) (i : Fin 6) : ℤ := if i ∈ A then 0 else 1

def product (A : Slots) : ℤ :=
  ∏ i, (bit A (edges i).1 - bit A (edges i).2)

noncomputable def point (i : Fin 6) : ℂ := bit left i

theorem products (A : Slots) (ha : A.card = 3) :
    product A = (if A = left then 1 else 0) + (if A = right then 1 else 0) := by
  have h : ∀ B ∈ (Finset.univ : Slots).powersetCard 3,
      product B = (if B = left then 1 else 0) + (if B = right then 1 else 0) := by
    decide +kernel
  exact h A (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ha⟩)

theorem term_value (σ : Perm6) :
    eval point (term σ) = (if mask σ = left then 1 else 0) +
      (if mask σ = right then 1 else 0) := by
  have h (i : Fin 6) : point (σ i) = (bit (mask σ) i : ℂ) := by
    simp [point,bit,mask_mem]
  have he : eval point (term σ) = (product (mask σ) : ℂ) := by
    simp only [term,product,map_prod,map_sub,eval_X,h,Int.cast_prod,Int.cast_sub]
  rw [he,products _ (by rw [mask,Finset.card_map]; decide)]
  push_cast
  rfl

theorem graph_value : eval point S = 72 := by
  rw [S,map_sum]
  simp only [term_value,Finset.sum_add_distrib]
  have he (A : Slots) : (∑ σ : Perm6, if mask σ = A then (1:ℂ) else 0) = number A := by
    simp [number]
  rw [he,he,count_triple left (by decide),count_triple right (by decide)]
  norm_num

theorem diagonal (i : Fin 6) (hi : i ∈ left) : point i = 0 := by simp [point,bit,hi]

theorem vanishes {f : P 5} {c : ℕ} (hc : 0 < c) (hf : f ∈ relativeIdeal 0 left c) :
    eval point f = 0 := by
  have hz : relativeIdeal 0 left c ≤ RingHom.ker (eval point) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨w,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,relativeGenerator,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨0,hc⟩ : Fin c))
    rw [diff,map_sub,eval_X,eval_X,diagonal _ (w _).prop,diagonal 0 (by decide),sub_self]
  exact hz hf

end FQHEResearch.JainA09Value
