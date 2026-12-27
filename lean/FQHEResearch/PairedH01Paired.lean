import FQHEResearch.PairedH01Order

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA08OriginOrder
open FQHEResearch.JainA02NativeClusterOrder

variable {m : ℕ}

def groups (k : ℕ) : Finset (Finset (Fin (N k+1))) :=
  Finset.univ.powersetCard ((k+4)/2)

/-- The actual electronic polynomial (VIII.5), with no group labels left. -/
noncomputable def paired (k p : ℕ) : P (N k) :=
  ∑ I ∈ groups k, pairTerm p I

private theorem rename_compl (I : Finset (Fin (m+1))) (σ : Equiv.Perm (Fin (m+1))) :
    (Iᶜ).map σ.toEmbedding = (I.map σ.toEmbedding)ᶜ := by
  ext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  simp

theorem paired_parity (k p : ℕ) (σ : Equiv.Perm (Fin (N k+1))) :
    rename σ (paired k p) =
      (((Equiv.Perm.sign σ : ℤ) : P (N k))^(p-1)) * paired k p := by
  unfold paired
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_bij (fun I _ => I.map σ.toEmbedding)
  · intro I hI
    simp only [groups, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.card_map] at hI ⊢
    exact hI
  · intro I _ J _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro J hJ
    refine ⟨J.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [groups, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.card_map] at hJ ⊢
      exact hJ
    · ext i
      obtain ⟨i,rfl⟩ := σ.surjective i
      simp
  · intro I _
    simp only [pairTerm, map_mul, map_pow, squareDelta_rename, rename_compl,
      Delta_rename, mul_pow, mul_assoc]

theorem group_degree (k : ℕ) (hk : k % 2 = 0) (I : Finset (Fin (N k+1)))
    (hi : I ∈ groups k) (a : Fin (N k+1)) :
    degreeOf a (squareDelta I^3 * squareDelta Iᶜ) ≤ 3*(k+3)-3 := by
  have hc := (Finset.mem_powersetCard.mp hi).2
  have hd : (Iᶜ).card = N k+1-I.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hn := count_eq k
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (degreeOf_pow_le _ _ _) le_rfl).trans
  by_cases ha : a ∈ I
  · have h := squareDelta_degree I a ha
    have h' := squareDelta_outside Iᶜ a (by simpa)
    omega
  · have h := squareDelta_outside I a ha
    have h' := squareDelta_degree Iᶜ a (by simpa)
    omega

theorem paired_flux (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) (a : Fin (N k+1)) :
    degreeOf a (paired k p) ≤ p*(2*(k+3)-1)+(k+3)-2 := by
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro I hI
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add (degreeOf_pow_le _ _ _) (group_degree k hk I hI a)).trans
  rw [Delta_coordinate_degree, show 2*(k+3)-1 = N k by unfold N; omega]
  rw [show p*N k = (p-1)*N k + N k by
    conv_rhs => rhs; rw [← one_mul (N k)]
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 1 ≤ p by omega)]]
  have hn := count_eq k
  omega

theorem paired_order (k p : ℕ) (hp : 0 < p) (S : Finset (Fin (N k+1))) (o : Fin (N k+1))
    (ho : o ∈ S) (hl : 2 ≤ S.card) (hu : S.card ≤ 5) :
    paired k p ∈ relativeIdeal o S (physicalCut p S.card) := by
  apply Submodule.sum_mem
  intro I _
  have h := term_order p S I o ho
  have hs := cost_small S.card (S ∩ I).card hl hu
    (Finset.card_le_card Finset.inter_subset_left)
  have he := cut_remultiply 1 p S.card (by decide) hp hl (by omega)
  rw [relative_order_iff] at h ⊢
  intro d hd
  exact le_trans (by omega) (h d hd)

theorem paired_in_Z (k p : ℕ) (hp : 0 < p) (hk : k % 2 = 0) : paired k p ∈ Z k p := by
  change AlgebraicZero (k+3) p _
  refine ⟨count_eq k, paired_parity k p, paired_flux k p hp hk, ?_, ?_, ?_, ?_⟩
  all_goals
    intro S o hS ho
    simpa [physicalCut, hS] using paired_order k p hp S o ho (by omega) (by omega)

end FQHEResearch.PairedH01
