import FQHEResearch.JainK01Enlarged
import FQHEResearch.JainK01Descent
import FQHEResearch.JainK01Orthogonal
import FQHEResearch.JainA09Minimum

/-! Paper II, (A.7). Use one orthogonal complement of the internal
determinant span for all the spectators. Its first transverse jet
has the degree budget of Paper I, with the Vandermonde retained. -/

namespace FQHEResearch.JainK01Step
open FQHEResearch
open JainK01Tensor JainK01Projection JainK01Invariant JainK01Parent JainK01Descent
open JainK01Subgroup JainK01Enlarged JainK01Orthogonal
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA02FluxBasis JainA06 JainA09Coefficients JainA09Tensor
open JainA09Jet JainA09Minimum

variable {N M k p u t : ℕ} {S : Finset (Index N)} {x : H N M}

theorem subgroup (hp : 1 ≤ p) (hu : 2*u ≤ (k+1+1)*M) (hx : B (k+1) p u x = 0)
    (hS : S.card = k+1) (i : Index N) (hi : i ∉ S) :
    reject (lifted (frame S hS) M p) x ∈ highRelativeSpan (insert i S) (u+1) := by
  let T := insert i S
  have ht : T.card = k+1+1 := by unfold T; rw [Finset.card_insert_of_not_mem hi,hS]
  have he : cluster (frame S hS) = S := frame_set S hS
  have he' : cluster (frame T ht) = T := frame_set T ht
  have hv := (B_zero _ _ _ _).mp hx T
  rw [term,dif_pos ht,averaged_space _ hp hu,he'] at hv
  have hsub : lifted (frame T ht) M p ≤ lifted (frame S hS) M p := by
    apply lifted_le _ _ hp
    rw [he,he']
    exact Finset.subset_insert _ _
  have hW := enlarged (frame S hS) (i:=i) (by rwa [he]) (M:=M) hp
  rw [he] at hW
  exact reject_high hW (by rw [Finset.card_insert_of_not_mem hi,hS]; exact hu)
    i (Finset.mem_insert_self _ _) ((sup_le_sup_left hsub _) hv)

theorem strict_budget {r : ℕ} (hs : 2 ≤ (Sᶜ).card) (hr : r ≤ t) (htu : t ≤ u)
    (hb : S.card*M < (Sᶜ).card*(u+1-t) + 2*t) :
    S.card*M < (Sᶜ).card*(u+1-r) + 2*r := by
  have he : u+1-r = u+1-t+(t-r) := by omega
  rw [he,Nat.mul_add]
  have hm := Nat.mul_le_mul_right (t-r) hs
  omega

theorem step (hp : 1 ≤ p) (hu : 2*u ≤ (k+1+1)*M) (ht : 2*t ≤ (k+1)*M)
    (hs : k+1+2 ≤ N+1) (htu : t ≤ u)
    (hb : (k+1)*M < (N-k)*(u+1-t)+2*t)
    (hx : B (k+1) p u x = 0) : B k p t x = 0 := by
  rw [B_zero]
  intro S
  unfold term
  split
  next hS =>
    have he : cluster (frame S hS) = S := frame_set S hS
    rw [averaged_space _ hp ht,he]
    apply recover
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨f,hf⟩ := (physicalEquiv N M).surjective (reject (lifted (frame S hS) M p) x)
    rw [← hf,← relative_equals_highest_sectors S o ho,relativeH_mem]
    by_contra h
    obtain ⟨r,hr,hm,hd⟩ := first_failure ho h
    have hc := complement_size hS
    have hb' := strict_budget (S:=S) (M:=M) (by omega) (by omega : r ≤ t) htu (by
      rw [hS,show (Sᶜ).card = N-k by omega]
      exact hb)
    apply not_le_of_gt hb'
    refine (first_bounds (u:=u+1) ho f hm hd ?_).1
    intro d hne _ i hi
    have ht' := subgroup hp hu hx hS i hi
    have hi' : o ∈ insert i S := Finset.mem_insert_of_mem ho
    rw [← hf,← relative_equals_highest_sectors _ _ hi',relativeH_mem] at ht'
    exact (ideal_iff hi' _ _).mp ht' d hne
  next => rfl

end FQHEResearch.JainK01Step
