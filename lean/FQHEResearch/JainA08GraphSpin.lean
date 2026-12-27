import FQHEResearch.JainA08GraphPolynomial
import FQHEResearch.JainA02OriginalSinglet
import FQHEResearch.JainA02SingletRelative

/-! Paper I, §23. The two infinitesimal equations for the graph
polynomials follow from translation invariance and weighted regularity. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainA02OriginalSinglet

variable {h r N : ℕ}

theorem weight_total (h r : ℕ) :
    (∑ u : Vertex h r, ∑ v, wt u v) = (1+2*h+r) * (3*(2*h+r)) := by
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun u _ => degree (h:=h) (r:=r) u)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    card_vertex,nsmul_eq_mul,Nat.cast_id] at ht
  rw [Finset.sum_comm (f := fun u v : Vertex h r => wt v u),Nat.mul_assoc 2] at ht
  omega

theorem state_raise (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) :
    globalRaise (state e p) = 0 := by
  have hd : globalRaise (Delta N) = 0 := by
    apply globalRaise_prod_zero
    intro a _
    exact globalRaise_diff _ _
  have hg : globalRaise (G e) = 0 := by
    rw [G,globalRaise_sum]
    apply Finset.sum_eq_zero
    intro σ _
    apply globalRaise_prod_zero
    intro u _
    apply globalRaise_prod_zero
    intro v _
    exact globalRaise_pow_zero _ (globalRaise_diff _ _) _
  rw [state,globalRaise_mul,globalRaise_pow_zero _ hd,hg,zero_mul,mul_zero,add_zero]

theorem term_euler (e : Vertex h r ≃ Fin (N+1)) :
    globalEuler (term e) = C ((((1+2*h+r) * (3*(2*h+r))) : ℕ) : ℂ) * term e := by
  rw [← weight_total h r]
  simp only [Nat.cast_sum]
  unfold term raw
  apply Euler_prod
  intro u _
  apply Euler_prod
  intro v _
  have he : globalEuler (X (e u) - X (e v) : P N) =
      C (1 : ℂ)*(X (e u) - X (e v)) := by
    unfold globalEuler
    rw [vector_sub,vector_X _ _ _ (Finset.mem_univ _),vector_X _ _ _ (Finset.mem_univ _)]
    simp
  simpa only [mul_one] using Euler_pow _ _ he (wt u v)

theorem G_euler (e : Vertex h r ≃ Fin (N+1)) :
    globalEuler (G e) = C ((((1+2*h+r) * (3*(2*h+r))) : ℕ) : ℂ) * G e := by
  unfold globalEuler G
  rw [JainA02HighestWeightDegree.vector_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ _ => term_euler (e.trans σ))

private theorem full_degree (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (p-1)*(2*n).choose 2 + n*(3*(n-1)) = n*(p*(2*n-1)+n-2) := by
  rw [choose_two_even]
  have hm : p*(2*n-1) = (p-1)*(2*n-1)+(2*n-1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  rw [hm,show (p-1)*(2*n-1)+(2*n-1)+n-2 = (p-1)*(2*n-1)+3*(n-1) by omega]
  ring

theorem state_euler (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (hp : 1 ≤ p) :
    globalEuler (state e p) =
      C (((1+2*h+r)*(p*(2*(1+2*h+r)-1)+(1+2*h+r)-2) : ℕ) : ℂ) * state e p := by
  have hc := Fintype.card_congr e
  rw [card_vertex,Fintype.card_fin] at hc
  rw [state,Euler_mul _ _ _ _ (Euler_pow _ _ (Euler_Delta N) _) (G_euler e)]
  rw [← full_degree _ p (by omega) hp,hc,show 1+2*h+r-1 = 2*h+r by omega]
  simp only [Nat.cast_add,Nat.cast_mul]

end FQHEResearch.JainA08Graph
