import FQHEResearch.PairedH03Probe

/-! Swapping the last two local labels changes the spectator polynomial
only in positive relative order. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02TargetClusterOrder JainA05LocalOrders

variable {N : ℕ} {r : Sites N} {t : ℂ} {ρ : Fin (N+1) → Fin (N+1)}
  {F G : P N}

theorem flip_difference (h : TwoPairs r ρ) (Q : P N) :
    rename (ρ ∘ flip r) Q - rename ρ Q ∈ J r 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add A B hA hB =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ hA hB
  | mul_X A i hA =>
    have hd : X (ρ (flip r i)) - X (ρ i) ∈ J r 1 := by
      by_cases hi : i ∈ cluster r
      · exact Graph.gap_mem (h.flip _ hi) (h.maps _ hi)
      have h4 : i ≠ r 4 := by rintro rfl; exact hi (site_mem _ _)
      have h5 : i ≠ r 5 := by rintro rfl; exact hi (site_mem _ _)
      simp [flip,Equiv.swap_apply_of_ne_of_ne h4 h5]
    rw [map_mul,map_mul,rename_X,rename_X,Function.comp_apply,
      show rename (ρ ∘ flip r) A * X (ρ (flip r i)) - rename ρ A * X (ρ i) =
        (rename (ρ ∘ flip r) A-rename ρ A)*X (ρ (flip r i)) +
          rename ρ A*(X (ρ (flip r i))-X (ρ i)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hA) (Ideal.mul_mem_left _ _ hd)

def readSum (r : Sites N) (ρ : Fin (N+1) → Fin (N+1)) (F : P N) :=
  rename ρ F + rename (ρ ∘ flip r) F

theorem read_product (h : TwoPairs r ρ) (hf : F ∈ J r 18)
    (hp : readSum r ρ F ∈ probe r t) (G : P N) : readSum r ρ (F*G) ∈ probe r t := by
  apply probe_of_diff (probe_mul hp (rename ρ G))
  rw [readSum,readSum,map_mul,map_mul,add_mul,add_sub_add_left_eq_sub,← mul_sub]
  exact relative_mul _ _ 18 1 _ _ (transport_order h hf).2 (flip_difference h G)

theorem read_congr (h : TwoPairs r ρ) (he : F - G ∈ J r 19)
    (hp : readSum r ρ G ∈ probe r t) : readSum r ρ F ∈ probe r t := by
  apply probe_of_diff hp
  rw [readSum,readSum,add_sub_add_comm,← map_sub,← map_sub]
  exact Ideal.add_mem _ (transport_order h he).1 (transport_order h he).2

theorem read_average {I : Type} (S : Finset I) (A : I → P N)
    (hs : ∀ σ : Equiv.Perm (Fin (N+1)), rename σ (∑ i ∈ S, A i) = ∑ i ∈ S, A i)
    (hp : ∀ (r : Sites N) (ρ), TwoPairs r ρ → ∀ i ∈ S, readSum r ρ (A i) ∈ probe r t) :
    Contact t (∑ i ∈ S, A i) := by
  intro r ρ h
  have ha := (probe r t).sum_mem (hp r ρ h)
  have he : (∑ i ∈ S, readSum r ρ (A i)) = (2 : ℂ) • rename ρ (∑ i ∈ S, A i) := by
    simp only [readSum,sum_add_distrib,← map_sum,← rename_rename,hs]
    rw [two_smul]
  rw [he] at ha
  have hb := (probe r t).smul_mem (2:ℂ)⁻¹ ha
  rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hb
  exact hb

end FQHEResearch.PairedH03
