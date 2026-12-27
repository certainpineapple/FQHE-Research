import FQHEResearch.JainA05ProbeExchange
import FQHEResearch.JainA08OriginOrder

/-! Paper I, §12. A measurement missing a whole triple vanishes.
The argument uses only the ideal and the commutation with spectator
multiplication. It also applies to coefficient extraction. -/

open MvPolynomial
namespace FQHEResearch.JainA05ProbeIdeal
open JainA02RelativeIdeal JainA02HighestWeightDegree JainA08OriginOrder
open JainA05Detector

variable {N q : ℕ}

/-- A map between two polynomial spaces that intertwines one cluster's
differences carries every power of its relative ideal to the same power. -/
theorem transport {S : Finset (Fin (N+1))} {T : Finset (Fin (q+1))}
    {o : Fin (N+1)} {u : Fin (q+1)} {c : ℕ} (A : P N →ₗ[ℂ] P q)
    (r : {i // i ∈ S} → {j // j ∈ T})
    (hA : ∀ i : {i // i ∈ S}, ∀ G, A (diff o i.val*G) = diff u (r i).val*A G)
    {F : P N} (hF : F ∈ relativeIdeal o S c) : A F ∈ relativeIdeal u T c := by
  suffices ∀ G, A (G*F) ∈ relativeIdeal u T c by simpa using this 1
  unfold relativeIdeal at hF
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨w,rfl⟩ := hf
    intro G
    have he : A (relativeGenerator o S w*G) =
        relativeGenerator u T (r ∘ w)*A G := by
      unfold relativeGenerator
      induction c with
      | zero => simp
      | succ c ih =>
        rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_assoc,mul_assoc,hA]
        rw [ih (fun i => w i.succ)]
        rfl
    rw [mul_comm,he]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self _))
  | zero => intro G; simp
  | add f g _ _ hf hg =>
    intro G
    rw [mul_add,map_add]
    exact Ideal.add_mem _ (hf G) (hg G)
  | smul a f _ hf =>
    intro G
    rw [smul_eq_mul,← mul_assoc]
    exact hf _

theorem shift_relative {S : Finset (Fin (N+1))} {o : Fin (N+1)} {c : ℕ}
    (x : Fin (N+1) → ℂ) (hx : ∀ i ∈ S, x i = x o) {F : P N}
    (hf : F ∈ relativeIdeal o S c) : shift x F ∈ relativeIdeal o S c := by
  refine transport (shift x).toLinearMap id ?_ hf
  intro i G
  simp [shift,diff,hx i.val i.prop]

def triple (i : Fin (q+1)) : Finset (Fin (ambient q + 1)) :=
  Finset.univ.image (slot i)

theorem slot_inj (i : Fin (q+1)) : Function.Injective (slot i) :=
  fun _ _ h => (slot_injective h).2

@[simp] theorem triple_card (i : Fin (q+1)) : (triple i).card = 3 := by
  rw [triple,Finset.card_image_of_injective _ (slot_inj i)]
  simp

@[simp] theorem slot_mem (i : Fin (q+1)) (j : Fin 3) : slot i j ∈ triple i :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem exponent_lt (p : ℕ) (hp : 1 ≤ p) (σ : Choices q) (i : Fin (q+1)) :
    subsetDegree (triple i) (exponent p σ) < 3*p-1 := by
  rw [subsetDegree,triple,Finset.sum_image (slot_inj i).injOn]
  simp only [exponent_slot]
  rw [Equiv.sum_comp (σ i) (order p)]
  simp [Fin.sum_univ_succ,order,ell]
  split_ifs <;> omega

theorem missed {p : ℕ} (hp : 1 ≤ p) (w : Fin (q+1) → ℂ)
    (i : Fin (q+1)) (F : P (ambient q))
    (hf : F ∈ relativeIdeal (slot i 0) (triple i) (3*p-1)) :
    detector p w F = 0 := by
  have hs := shift_relative (centers w) (fun a ha => by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    rw [centers_slot,centers_slot]) hf
  have h := relative_to_origin (slot_mem i 0) hs
  rw [detector_apply]
  apply Finset.sum_eq_zero
  intro σ _
  exact mul_eq_zero_of_right _ (by_contra fun hn =>
    (Nat.not_le.mpr (exponent_lt p hp σ i)) (h _ hn))

end FQHEResearch.JainA05ProbeIdeal
