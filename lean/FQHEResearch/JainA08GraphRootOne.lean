import FQHEResearch.JainA08GraphRootOrders

/-! The closed graph coefficient in Eq. (sq:coeff), for all n ≥ 3. -/

open MvPolynomial
set_option synthInstance.maxSize 512
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel

variable {N n r : ℕ}

theorem count_terms {I J : Type*} [Fintype I] [Fintype J] (f : J → ℂ) (c : ℂ) (e : I → J)
    (hi : Function.Injective e) (he : ∀ i, f (e i) = c)
    (hs : ∀ j, f j ≠ 0 → ∃ i, e i = j) :
    ∑ j, f j = (Fintype.card I : ℂ) * c := by
  classical
  symm
  calc
    _ = ∑ _i : I, c := by simp
    _ = _ := by
      apply Finset.sum_bij_ne_zero (fun i _ _ => e i)
      · exact fun _ _ _ => Finset.mem_univ _
      · exact fun _ _ _ _ _ _ h => hi h
      · intro j _ hj
        obtain ⟨i,rfl⟩ := hs j hj
        exact ⟨i,Finset.mem_univ _,(he i) ▸ hj,rfl⟩
      · exact fun i _ _ => (he i).symm

theorem packed_one (hN : N+1 = 2*(r+3)) (e : Vertex 1 r ≃ Fin (N+1)) :
    coeff (packed r) (rename (cluster hN) (G e)) =
      2^r * ((-1:ℂ)^r.choose 2 * 32 * (r.factorial : ℂ)) := by
  rw [cluster_one,coeff_sum]
  have H := count_terms (fun π : Equiv.Perm (Vertex 1 r) => coeff (packed r) (identified π))
    ((-1:ℂ)^r.choose 2) orderMap orderMap_injective order_coeff
    (fun _ hn => (identified_tight hn).order)
  rw [H,card_orders]
  push_cast
  ring

theorem graph_root_one (hN : N+1 = 2*(r+3)) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers (r+3)) (hi : i.val = 1) :
    coeff (rootLabel hN p) (graph hN p i) = (-1:ℂ)^r.choose 2 * 32 * (r.factorial : ℂ) := by
  rw [graph_root_reduce hN (by omega) p hp]
  apply mul_left_cancel₀ (pow_ne_zero r (show (2:ℂ) ≠ 0 by norm_num))
  rw [← residual_packed]
  have H (a b : ℕ) (e : Vertex a b ≃ Fin (N+1)) (ha : a = 1) (hb : b = r) :
      coeff (packed r) (rename (cluster hN) (G e)) =
        2^r * ((-1:ℂ)^r.choose 2 * 32 * (r.factorial : ℂ)) := by
    subst a b
    exact packed_one hN e
  exact H _ _ (frame hN i) hi (by have := row_size i; omega)

theorem graph_root_large (hN : N+1 = 2*n) (hn : 3 ≤ n) (p : ℕ) (hp : 1 ≤ p)
    (i : Layers n) :
    coeff (rootLabel hN p) (graph hN p i) =
      if i.val = 1 then (-1:ℂ)^(n-3).choose 2 * 32 * ((n-3).factorial : ℂ) else 0 := by
  split
  · rename_i hi
    obtain ⟨r,rfl⟩ : ∃ r, n = r+3 := ⟨n-3,by omega⟩
    rw [Nat.add_sub_cancel]
    exact graph_root_one hN p hp i hi
  · by_cases hi : i.val = 0
    · exact graph_root_below hN hn p hp i hi
    · exact graph_root_above hN p hp i (by omega)

end FQHEResearch.JainA08Graph
