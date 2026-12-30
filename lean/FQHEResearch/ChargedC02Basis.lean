import FQHEResearch.ChargedC02Tune

/-! A full set of ordinary rows giving identity paired samples
at the prescribed centres in the two-hole construction. -/

open Polynomial
namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows

variable {p k m r : ℕ} {z : Fin k → ℂ} {S : Finset ℂ}

theorem shifted_ne (p : ℕ) (k : ℕ) :
    ((p*(2*k+1)+2:ℕ):ℂ) - chargedPowerC p * k ≠ 0 := by
  have he : (((p*(2*k+1)+2:ℕ):ℂ) - chargedPowerC p * k) * 2 =
      ((3*p*k + 2*p + k + 4 : ℕ) : ℂ) := by
    unfold chargedPowerC
    push_cast
    ring
  exact left_ne_zero_of_mul (he.symm ▸
    (Nat.cast_ne_zero.mpr (by omega) : ((3*p*k+2*p+k+4:ℕ):ℂ) ≠ 0))

theorem insertions_off {t : Args r} (ht : ∀ i, t i ∈ S) {x : ℂ} (hx : x ∉ S) :
    eval x (insertions p t 0 none) ≠ 0 := by
  rw [insertions,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hj : x ≠ t j := fun h => hx (h.symm ▸ ht j)
  simp [sub_ne_zero.mpr hj]

theorem centre_basis (p : ℕ) (hk : m+2 = k) (hz : Function.Injective z)
    (hs : ∀ i, z i ∉ S) {t : Args 2} (ht : ∀ i, t i ∈ S) {κ : ℂ} (hκ : κ ≠ 0) :
    ∃ d : Fin (width k) → Row,
      (∀ i, d i ∈ chargedOriginalRowSpace m ((p*(2*k+1)+2:ℕ):ℂ)) ∧
      sample (fun i => cleared p S t 0 none (d i)) (centres κ (chargedPowerC p) z) ≠ 0 := by
  classical
  let e := chargedB02AllColumnEquiv k
  let h (i : Fin (width k)) (j : Fin k ⊕ Fin k) : ℂ := if e i = j then 1 else 0
  have hh := fun i => prescribed_pair hz hk _ _ _ hκ (shifted_ne p k)
    (chargedCenterProduct S) (insertions p t 0 none)
    (fun j => mul_ne_zero (chargedCenterProduct_eval_ne_zero_off _ _ (hs j))
      (insertions_off ht (hs j))) (fun j => h i (.inl j)) (fun j => h i (.inr j))
  choose d hd he using hh
  refine ⟨d,hd,?_⟩
  have he' (i j : Fin (width k)) :
      centres κ (chargedPowerC p) z j (cleared p S t 0 none (d i)) = h i (e j) := by
    change Sum.elim (fun a => valueF κ (chargedPowerC p) (z a))
      (fun a => valueB (z a)) (e j) _ = _
    cases e j with
    | inl a => exact (he i a).1
    | inr a => exact (he i a).2
  let R := fun i => cleared p S t 0 none (d i)
  have hM : (Matrix.of fun i j => centres κ (chargedPowerC p) z j (R i)) = 1 := by
    ext i j
    simp [R,he',h,Matrix.one_apply]
  change (Matrix.of fun i j => centres κ (chargedPowerC p) z j (R i)).det ≠ 0
  rw [hM,Matrix.det_one]
  exact one_ne_zero

end FQHEResearch.ChargedC02
