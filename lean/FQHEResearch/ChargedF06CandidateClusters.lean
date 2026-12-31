import FQHEResearch.ChargedF06CandidateOrder
import FQHEResearch.JainA05LocalOrdersSplit

/-! Local diagonal orders of the two-block P.24 sum. These are necessary
clustering tests and hold independently of the row-image question. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02TargetClusterOrder JainA02RelativeOrderExact
open JainA05LocalOrders

def residualCut (s : ℕ) : ℕ := if s = 3 then 2 else if s = 4 then 6 else if s = 5 then 11 else 0

theorem block_count (l : ℕ) (S : Finset (Fin (l+3))) :
    (Finset.univ.filter (fun i : Fin (l+1) => Fin.castAdd 2 i ∈ S)).card +
      (Finset.univ.filter (fun i : Fin 2 => Fin.natAdd (l+1) i ∈ S)).card = S.card := by
  classical
  have h : (∑ i : Fin (l+3), if i ∈ S then 1 else 0) = S.card := by simp
  change (∑ i : Fin ((l+1)+2), if i ∈ S then 1 else 0) = S.card at h
  rw [Fin.sum_univ_add] at h
  simpa only [Finset.card_filter] using h

theorem block_budget (a b l : ℕ) (hl : 3 ≤ l) (hb : b ≤ 2)
    (hs : 2 ≤ a+b) (hu : a+b ≤ 5) :
    residualCut (a+b) ≤ a.choose 2*2+b.choose 2*(2*l) := by
  have ha : a ≤ 5 := by omega
  interval_cases b <;> interval_cases a <;> norm_num [residualCut,Nat.choose] at * <;> omega

theorem seed_order (l : ℕ) (hl : 3 ≤ l) (S : Finset (Fin (l+3)))
    (o : Fin (l+3)) (hs : 2 ≤ S.card) (hu : S.card ≤ 5) :
    seed l ∈ relativeIdeal o S (residualCut S.card) := by
  classical
  let A := Finset.univ.filter (fun i : Fin (l+1) => Fin.castAdd 2 i ∈ S)
  let B := Finset.univ.filter (fun i : Fin 2 => Fin.natAdd (l+1) i ∈ S)
  have hc : A.card+B.card = S.card := block_count l S
  have hb : B.card ≤ 2 := by simpa using B.card_le_univ
  have h := relative_mul S o _ _ _ _
    (renamed_delta_order (N:=l+2) (m:=l) (Fin.castAdd 2) S o 2)
    (renamed_delta_order (N:=l+2) (m:=1) (Fin.natAdd (l+1)) S o (2*l))
  unfold seed
  apply relative_weaken S o _ h
  change residualCut S.card ≤ A.card.choose 2*2+B.card.choose 2*(2*l)
  rw [← hc]
  exact block_budget _ _ _ hl hb (by omega) (by omega)

theorem symSeed_order (l : ℕ) (hl : 3 ≤ l) (S : Finset (Fin (l+3)))
    (o : Fin (l+3)) (ho : o ∈ S) (hs : 2 ≤ S.card) (hu : S.card ≤ 5) :
    symSeed l ∈ relativeIdeal o S (residualCut S.card) := by
  classical
  unfold symSeed
  apply Submodule.sum_mem
  intro σ _
  let T := S.image σ.symm
  have hc : T.card = S.card := Finset.card_image_of_injective _ σ.symm.injective
  have ht (i) (hi : i ∈ T) : σ i ∈ S := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    simpa using hj
  have h := relative_rename (⇑σ) ht
    (seed_order l hl T (σ.symm o) (by omega) (by omega))
  rw [σ.apply_symm_apply,hc] at h
  exact h

theorem omega_order (l p : ℕ) (hl : 3 ≤ l) (hp : 1 ≤ p)
    (S : Finset (Fin (l+3))) (o : Fin (l+3)) (ho : o ∈ S)
    (hs : 2 ≤ S.card) (hu : S.card ≤ 5) :
    omega l p ∈ relativeIdeal o S (p*S.card.choose 2+residualCut S.card-S.card.choose 2) := by
  have hd := JainA02TargetClusterOrder.Delta_pow_relative_order S o ho (p-1)
  have hh := relative_mul S o _ _ _ _ hd (symSeed_order l hl S o ho hs hu)
  have he : (p-1)*S.card.choose 2+residualCut S.card =
      p*S.card.choose 2+residualCut S.card-S.card.choose 2 := by
    have hp' : p-1+1 = p := by omega
    have hm : (p-1)*S.card.choose 2+S.card.choose 2 = p*S.card.choose 2 := by
      calc
        _ = ((p-1)+1)*S.card.choose 2 := by ring
        _ = _ := by rw [hp']
    omega
  rw [he] at hh
  exact hh

end FQHEResearch.OrderJump
