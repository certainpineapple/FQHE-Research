import FQHEResearch.LaughlinE04Reverse
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n r u L m : ℕ}

def box (n L : ℕ) : Expo n := Finsupp.equivFunOnFinite.symm (fun _ => L)

@[simp] lemma box_apply (i : Fin n) : box n L i = L := rfl

def incidence (i j : Fin n) : Expo n := Finsupp.single i 1 + Finsupp.single j 1

lemma incidence_sum (n : ℕ) :
    ∑ i, ∑ j ∈ Ioi i, incidence (n := n) i j = box n (n-1) := by
  ext k
  simp only [incidence, Finsupp.finset_sum_apply, Finsupp.add_apply, sum_add_distrib,
    Finsupp.single_apply, box_apply]
  have h (i : Fin n) : ∑ j ∈ Ioi i, (if j = k then 1 else 0 : ℕ) =
      if i < k then 1 else 0 := by simp
  simp_rw [h]
  have hs : ∑ i : Fin n, (if i < k then 1 else 0 : ℕ) = k.val := by
    rw [← sum_filter]
    have he : univ.filter (fun i => i < k) = Iio k := by ext; simp
    simp [he]
  rw [hs, sum_eq_single k]
  · simp [Fin.card_Ioi]
    omega
  · intro i _ hi
    simp [hi]
  · simp

def reflected (n : ℕ) : P n := ∏ i, ∏ j ∈ Ioi i, (X i - X j)

lemma delta_reflected (n : ℕ) : delta n ∣ reflected n := by
  unfold delta deltaAt reflected
  refine prod_dvd_prod_of_dvd _ _ fun i _ => prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  rw [← neg_sub (X j) (X i)]
  exact ⟨-1, by simp⟩

lemma mirror_delta (n : ℕ) : Mirror (box n (n-1)) (delta n) (reflected n) := by
  rw [← incidence_sum]
  unfold delta deltaAt reflected
  apply mirror_prod
  intro i _
  apply mirror_prod
  intro j _
  have h := mirror_monomial (Finsupp.single j 1) (Finsupp.single i 1) 1
  rw [add_comm] at h
  exact h.sub (mirror_monomial _ _ _)

lemma mirror_pow (n r : ℕ) :
    Mirror (box n (r*(n-1))) (delta n ^ r) (reflected n ^ r) := by
  have h := mirror_prod (range r) (fun _ => delta n) (fun _ => reflected n)
    (fun _ => box n (n-1)) (fun _ _ => mirror_delta n)
  have he : r • box n (n-1) = box n (r*(n-1)) := by ext; simp
  simpa [he] using h

lemma mirror_nonzero {p q : P n} {b : Expo n} (h : Mirror b p q) (hp : p ≠ 0) :
    coeff b (q*p) ≠ 0 := by
  have he := h p 0
  simp only [add_zero, contract_apply] at he
  rw [he]
  apply ne_of_gt
  apply sum_pos
  · exact fun i hi => mul_self_pos.mpr (mem_support_iff.mp hi)
  · exact support_nonempty.mpr hp

/-- Finite coefficient positivity detects every polynomial in the inner box. -/
theorem readout_injective_box (hm : m+1 = 2*r) (hL : u + r*(n-1) ≤ L) (p : P n)
    (hp : ∀ e ∈ p.support, Fits u e) (hz : readout n m L p = 0) : p = 0 := by
  by_contra hne
  obtain ⟨q,hq⟩ := mirror_of_support (b := box n u) (p := p) (fun i hi => hp i hi)
  have h := (mirror_pow n r).mul hq
  have hn := mirror_nonzero h (mul_ne_zero (pow_ne_zero _ (delta_ne n)) hne)
  obtain ⟨v,hv⟩ := delta_reflected n
  have he : reflected n ^ r * q * (delta n ^ r * p) =
      (delta n * v ^ r * q) * (delta n ^ m * p) := by
    rw [hv, mul_pow]
    have H : delta n ^ r * delta n ^ r = delta n ^ m * delta n := by
      rw [← pow_add, show r+r = m+1 by omega, pow_succ]
    linear_combination (v ^ r * q * p) * H
  rw [he] at hn
  have hm' : delta n ^ m * p ∈ erased n L := readout_zero.mp hz
  have hh := Ideal.mul_mem_left (erased n L) (delta n * v ^ r * q) hm'
  exact hn (hh _ fun i => by simp; omega)

end FQHEResearch.LaughlinE04
