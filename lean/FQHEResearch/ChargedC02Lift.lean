import FQHEResearch.ChargedC02Basis
import FQHEResearch.ChargedC01Division
import FQHEResearch.ChargedC01Flux

/-! Introducing an extra clearing point preserves the extracted polynomial.
This lets the new detectors act on the whole old family. -/

open MvPolynomial
namespace FQHEResearch.ChargedC02
open ChargedC01 JainA02RelativeIdeal JainA05LocalRows JainA02FluxBasis Exciton

variable {p q r k : ℕ} {x : ℂ} {S : Finset ℂ} {t : Args r}

theorem omit_insert (hx : x ∉ S) (ht : ∀ i, t i ∈ S) (a : Option (Fin r)) :
    omitPoint (insert x S) t a = insert x (omitPoint S t a) ∧ x ∉ omitPoint S t a := by
  classical
  cases a with
  | none => exact ⟨rfl,hx⟩
  | some i =>
    have h : x ≠ t i := fun he => hx (he.symm ▸ ht i)
    simp [omitPoint,Finset.erase_insert_of_ne,h,h.symm,hx]

theorem state_insert (hx : x ∉ S) (ht : ∀ i, t i ∈ S) (m : Marks q r)
    (d : Fin (q+1) → Row) (u : Args r) :
    state p (insert x S) t m d u = denom q {x} * state p S t m d u := by
  have he (a : Marks q r) :
      prefactor (insert x S) t a = denom q {x} * prefactor S t a := by
    rw [prefactor,prefactor,denom,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨hi,hn⟩ := omit_insert hx ht (a i)
    rw [hi,chargedCenterProduct_insert _ _ hn,Finset.prod_singleton]
    change Polynomial.eval₂RingHom C (X i) (_ * _) = _ * Polynomial.eval₂RingHom C (X i) _
    simp
  rw [state_sum,state_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [he,mul_assoc,mul_smul_comm]

theorem extract_insert (hx : x ∉ S) (ht : ∀ i, t i ∈ S) {m : Marks q r}
    {d : Fin (q+1) → Row} {f : P q}
    (hf : Extracts (jet r) (state p S t m d) (denom q S * f)) :
    Extracts (jet r) (state p (insert x S) t m d) (denom q (insert x S) * f) := by
  intro L
  have he : denom q (insert x S) = denom q {x} * denom q S := by
    simp only [denom,Finset.prod_insert hx,Finset.prod_singleton,Finset.prod_mul_distrib]
  rw [he,mul_assoc]
  simp_rw [state_insert hx ht]
  exact hf (L.comp (LinearMap.mul ℂ _ (denom q {x})))

theorem realize_rows (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : r ≤ k) (hs : 0 ∉ S)
    (t : Args r) {m : Marks q r} (hm : Distinct m) (d : Fin (q+1) → Row)
    (hd : ∀ i, m i = none → d i ∈ chargedOriginalRowSpace (k-r) ((p*q+r:ℕ):ℂ)) :
    ∃ f ∈ (U q p ⊓ FluxSpace q (p*q+k) : Submodule ℂ (P q)),
      Extracts (jet r) (state p S t m d) (denom q S * f) := by
  refine divide_state hp hs t hm d (fun u => ?_)
  rw [Nat.add_assoc,state]
  apply Submodule.smul_mem
  rw [← alt_lift]
  exact alt_flux _ fun i => low_physical (cleared_mem (Nat.mul_pos hp hq) hr S t u _ (hd i))

end FQHEResearch.ChargedC02
