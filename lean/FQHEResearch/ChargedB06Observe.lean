import FQHEResearch.ChargedB06Step

/-! Transport the whole rank-one test one Vandermonde factor at a
time. The parameter t counts the number of layers already removed. -/

open Equiv
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal

variable {n f D : ℕ} {v : P (n+5)}

noncomputable def observe (p t : ℂ) (r : ℕ) (w : P (n+5)) (s : Fin n → ℤ) :=
  let u := cornerAt w r s
  (3*p+1)^2 * (u 1 1 - t*(u 0 1+u 1 0) + t^2*u 0 0) +
    (9*p^3+43*p^2+19*p+1) * (u 0 1-t*u 0 0) - 4*(p-1)^2*(2*p+1)*u 0 0

theorem Leading.observe_step (hv : Leading f D v) (p t : ℂ) (r : ℕ) (s : Fin n → ℤ) :
    observe p t (r+1) (dress (n+5) (r+2) v) s =
    ∑ σ : Perm (Fin n), sgn σ *
      observe p (t+1) r (dress (n+5) (r+1) v) (dropSpectators s σ) := by
  unfold observe
  simp only [hv.corner_step, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hx (b : ℤ) := hv.corner_zero (s:=dropSpectators s σ) (r:=r) (a := -1) (b:=b)
    (Or.inl (by decide))
  have hy (a : ℤ) := hv.corner_zero (s:=dropSpectators s σ) (r:=r) (b := -1) (a:=a)
    (Or.inr (by decide))
  simp only [sub_self,zero_sub,hx,hy]
  ring

theorem negative_observe (p t : ℂ) (r : ℕ) (w : P (n+5)) (s : Fin n → ℤ)
    (i : Fin n) (hi : s i < 0) : observe p t r w s = 0 := by
  have h (a b : ℤ) : cornerAt w r s a b = 0 := by
    by_contra hn
    have he := sample_nonneg hn (outside n i)
    rw [target_out] at he
    omega
  simp [observe,h]

end FQHEResearch.ChargedB06
