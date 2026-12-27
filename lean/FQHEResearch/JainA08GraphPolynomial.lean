import FQHEResearch.JainA08GraphBounds
import FQHEResearch.JainA02AlgebraicZeroUpper

/-! The physical graph states of §23, with the sum (not the average) over
all labellings. The auxiliary equivalence e chooses any initial labelling. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02AlgebraicZeroUpper

variable {h r N : ℕ}

noncomputable def raw {R : Type*} [CommRing R] (z : Vertex h r → R) : R :=
  ∏ u, ∏ v, (z u - z v) ^ wt u v

noncomputable def term (e : Vertex h r ≃ Fin (N+1)) : P N :=
  raw fun u => X (e u)

noncomputable def G (e : Vertex h r ≃ Fin (N+1)) : P N :=
  ∑ σ : Equiv.Perm (Fin (N+1)), term (e.trans σ)

noncomputable def state (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) : P N :=
  Delta N ^ (p-1) * G e

theorem G_symmetric (e : Vertex h r ≃ Fin (N+1)) (τ : Equiv.Perm (Fin (N+1))) :
    MvPolynomial.rename τ (G e) = G e := by
  unfold G
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => term (e.trans σ))]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [term, raw, map_prod, map_pow, map_sub, MvPolynomial.rename_X]
  rfl

theorem parity (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (τ : Equiv.Perm (Fin (N+1))) :
    MvPolynomial.rename τ (state e p) =
      (((Equiv.Perm.sign τ : ℤ) : P N) ^ (p-1)) * state e p := by
  simp only [state, map_mul, map_pow, G_symmetric, Delta_rename, mul_pow, mul_assoc]

private theorem edge_degree (e : Vertex h r ≃ Fin (N+1)) (a u v : Vertex h r) :
    degreeOf (e a) ((X (e u) - X (e v) : P N) ^ wt u v) ≤
      (if a = u then wt u v else 0) + (if a = v then wt u v else 0) := by
  apply (degreeOf_pow_le _ _ _).trans
  apply le_trans (Nat.mul_le_mul_left _ (degreeOf_sub_le _ _ _))
  simp only [degreeOf_X, e.injective.eq_iff]
  split_ifs <;> simp

theorem term_degree (e : Vertex h r ≃ Fin (N+1)) (i : Fin (N+1)) :
    degreeOf i (term e) ≤ 3*(2*h+r) := by
  obtain ⟨a, rfl⟩ := e.surjective i
  unfold term raw
  apply (degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ u, ∑ v, ((if a = u then wt u v else 0) + (if a = v then wt u v else 0)) :=
      Finset.sum_le_sum fun u _ => (degreeOf_prod_le _ _ _).trans
        (Finset.sum_le_sum fun v _ => edge_degree e a u v)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_add_distrib] using degree a

theorem G_degree (e : Vertex h r ≃ Fin (N+1)) (i : Fin (N+1)) :
    degreeOf i (G e) ≤ 3*(2*h+r) :=
  (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => term_degree (e.trans σ) i)

theorem flux (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (hp : 1 ≤ p) (i : Fin (N+1)) :
    degreeOf i (state e p) ≤ p*(2*(1+2*h+r)-1)+(1+2*h+r)-2 := by
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (degreeOf_pow_le _ _ _) (G_degree e i)).trans
  have hc := Fintype.card_congr e
  rw [card_vertex, Fintype.card_fin] at hc
  rw [Delta_coordinate_degree, show 2*(1+2*h+r)-1=N by omega]
  rw [show p*N = (p-1)*N + N by
    conv_rhs => rhs; rw [← one_mul N]
    rw [← Nat.add_mul, Nat.sub_add_cancel hp]]
  omega

end FQHEResearch.JainA08Graph
