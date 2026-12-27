import FQHEResearch.JainA08GraphRootFiber
import FQHEResearch.JainA08GraphRootDelta

/-! The coefficient after merging is exactly 2^r times the labelled
root coefficient. Consequently, the pairing bound already excludes
all graphs with h ≥ 2. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Support
open FQHEResearch.JainA08Occupation

variable {r m n N : ℕ}

theorem merged_coeff {I J : Type*} [DecidableEq J] (q : I → J)
    (f : MvPolynomial I ℂ) (e : J →₀ ℕ) :
    coeff e (rename q f) = ∑ d ∈ f.support with Finsupp.mapDomain q d = e, coeff d f := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum,coeff_sum,rename_monomial,coeff_monomial,Finset.sum_filter]

theorem root_fusion (h : m = 2*(r+3)) {f : MvPolynomial (Fin m) ℂ}
    (hs : Supported 1 (indexedRoot h 1) f) (hsym : ∀ σ : Equiv.Perm (Fin m), rename σ f = f) :
    coeff (packed r) (rename (cluster h) f) = 2^r * coeff (rootLabel h 1) f := by
  classical
  have hc (b : Fin r → Bool) : coeff (shuffled h b) f = coeff (rootLabel h 1) f := by
    have H := coeff_rename_mapDomain _ (shuffle h b).injective f (rootLabel h 1)
    rw [hsym] at H
    exact H
  rw [merged_coeff]
  symm
  calc
    _ = ∑ _b : Fin r → Bool, coeff (rootLabel h 1) f := by simp
    _ = _ := by
      apply Finset.sum_bij_ne_zero (fun b _ _ => shuffled h b)
      · intro b _ hb
        exact Finset.mem_filter.mpr ⟨mem_support_iff.mpr ((hc b).symm ▸ hb), shuffled_pack h b⟩
      · exact fun _ _ _ _ _ _ e => shuffled_injective h e
      · intro d hd hne
        obtain ⟨b,rfl⟩ := shuffled_of_allowed (hs d hne) (Finset.mem_filter.mp hd).2
        exact ⟨b,Finset.mem_univ _,(hc b) ▸ hne,rfl⟩
      · exact fun b _ _ => (hc b).symm

theorem residual_packed (h : N+1 = 2*(r+3)) (i : Layers (r+3)) :
    coeff (packed r) (rename (cluster h) (residual h i)) =
      2^r * coeff (rootLabel h 1) (residual h i) :=
  root_fusion h (residual_supported h (by omega) i) (G_symmetric _)

theorem graph_root_above (h : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers n) (hi : 2 ≤ i.val) : coeff (rootLabel h p) (graph h p i) = 0 := by
  have he := row_size i
  obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
  rw [graph_root_reduce h (by omega) p hp]
  have hz : rename (cluster h) (residual h i) = 0 := by
    have eq : rename (cluster h) = aeval (R := ℂ) (fun j => X (cluster h j)) := by
      ext j; simp
    rw [eq]
    apply above_pairs (frame h i) _ (pairEmb.trans (seats h).toEmbedding)
    · intro s
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        cluster, Equiv.symm_apply_apply]
      rfl
    · rw [card_slot]; omega
  have H := (residual_packed h i).symm
  rw [hz,coeff_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ (by norm_num))

end FQHEResearch.JainA08Graph
