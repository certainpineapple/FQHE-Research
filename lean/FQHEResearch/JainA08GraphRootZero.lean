import FQHEResearch.JainA08GraphRootTriples

/-! In layer zero each slot has only two vertices. The required first
triple cannot occur. This argument applies for n ≥ 3. -/

open MvPolynomial
set_option synthInstance.maxSize 512
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel

variable {r h l n N : ℕ}

def labelling {I J A : Type*} (d : I ≃ A) (e : J ≃ A) :
    Equiv.Perm A ≃ (I ≃ J) where
  toFun σ := ((e.trans σ).trans d.symm).symm
  invFun π := (e.symm.trans π.symm).trans d
  left_inv σ := by ext i; simp
  right_inv π := by ext v; simp

theorem cluster_sum (hN : N+1 = 2*(r+3)) (e : Vertex h l ≃ Fin (N+1)) :
    rename (cluster hN) (G e) = ∑ σ, identified (labelling (seats hN) e σ) := by
  rw [G,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [term, raw, map_prod, map_pow, map_sub, rename_X]
  rfl

theorem cluster_one (hN : N+1 = 2*(r+3)) (e : Vertex 1 r ≃ Fin (N+1)) :
    rename (cluster hN) (G e) = ∑ π : Equiv.Perm (Vertex 1 r), identified π := by
  rw [cluster_sum]
  exact (labelling (seats hN) e).sum_comp identified

private theorem only_two (v : Vertex 0 l) (s : Slot 0 l) (he : slot v = s) :
    v = coreA s ∨ v = coreB s := by
  rcases v with (a|i) | (b|i)
  · exact .inl (congrArg coreA he)
  · exact Fin.elim0 i
  · exact .inr (congrArg coreB he)
  · exact Fin.elim0 i

theorem identified_zero_layer (π : Vertex 1 r ≃ Vertex 0 l) :
    coeff (packed r) (identified π) = 0 := by
  by_contra hc
  have hn : identified π ≠ 0 := by intro hz; simp [hz] at hc
  have hp := identified_adj hn big
  have hab := π.injective.ne (show coreA big ≠ coreB big by simp [coreA,coreB])
  have hac := π.injective.ne (show coreA big ≠ extraB 0 by simp [coreA,extraB])
  have hbc := π.injective.ne (show coreB big ≠ extraB 0 by simp [coreB,extraB])
  have he := (zero_edge hab hp.1 hp.2).1
  let s := slot (π (coreA big))
  rcases only_two _ s rfl with a|a <;> rcases only_two _ s he.symm with b|b <;>
    rcases only_two _ s (identified_first hc) with c|c <;> rw [a,b] at hab <;>
    rw [a,c] at hac <;> rw [b,c] at hbc <;> contradiction

theorem graph_root_below (hN : N+1 = 2*n) (hn : 3 ≤ n) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers n) (hi : i.val = 0) : coeff (rootLabel hN p) (graph hN p i) = 0 := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
  rw [graph_root_reduce hN (by omega) p hp]
  have H := (residual_packed hN i).symm
  have e (u v : ℕ) (d : Vertex u v ≃ Fin (N+1)) (hu : u = 0) :
      coeff (packed r) (rename (cluster hN) (G d)) = 0 := by
    subst u
    rw [cluster_sum,coeff_sum]
    exact Finset.sum_eq_zero fun _ _ => identified_zero_layer _
  exact (mul_eq_zero.mp (H.trans (e _ _ _ hi))).resolve_left (pow_ne_zero _ (by norm_num))

end FQHEResearch.JainA08Graph
