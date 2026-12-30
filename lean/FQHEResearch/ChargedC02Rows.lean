import FQHEResearch.ChargedC02Dets
import FQHEResearch.ChargedC01Roots

/-! Polynomial row dependence and the two zeros at an unused pole. -/

open Polynomial
namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows JainA05RowProducts

variable {p r : ℕ} {S : Finset ℂ} {t u : Args r} {m : Option (Fin r)} {i : Fin r}

theorem insertion_family (p : ℕ) (t : Args r) (m : Option (Fin r)) :
    Family (fun u => insertions p t u m) := by
  apply fam_prod _ (fun j u => if m = some j then 1 else X - C (t j - ↑p * u j))
  intro j _
  by_cases h : m = some j
  · simp only [if_pos h]
    exact fam_const _
  simp only [if_neg h,sub_eq_add_neg,← map_neg]
  have hf := (reg_const 0).sub ((reg_const (t j)).sub ((reg_const (p:ℂ)).mul (reg_arg j)))
  have hc := Family.term hf (1:ℂ[X])
  simp only [Algebra.smul_def,algebraMap_eq,mul_one,zero_add,zero_sub,sub_eq_add_neg] at hc
  exact (fam_const X).add hc

theorem cleared_family (p : ℕ) (S : Finset ℂ) (t : Args r) (m : Option (Fin r)) (d : Row) :
    Family (fun u => cleared p S t u m d) := by
  let L := chargedCenterProduct (omitPoint S t m)
  have hL := fam_const (r:=r) L
  have hA := (plain_family d m).map (LinearMap.fst ℂ ℂ[X] ℂ[X])
  have hB := (plain_family d m).map (LinearMap.snd ℂ ℂ[X] ℂ[X])
  have hQ := insertion_family p t m
  have h1 := hL.mul ((hA.mul hQ).add (hB.mul (hQ.map derivative)))
  have h2 := hL.mul (hB.mul hQ)
  have h := (h1.map (LinearMap.inl ℂ ℂ[X] ℂ[X])).add (h2.map (LinearMap.inr ℂ ℂ[X] ℂ[X]))
  simpa [cleared,JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,L,Prod.mk_add_mk] using h

theorem outside (ht : Function.Injective t) (hs : t i ∈ S) (hm : m ≠ some i) :
    t i ∈ omitPoint S t m := by
  cases m with
  | none => exact hs
  | some j =>
    classical
    exact Finset.mem_erase.mpr ⟨ht.ne (by rintro rfl; exact hm rfl),hs⟩

theorem outside_value {x : ℂ} (hx : x ∈ omitPoint S t m) (d : Row) :
    valueB x (cleared p S t u m d) = 0 := by
  change eval x (chargedCenterProduct _ * _) = _
  rw [eval_mul,chargedCenterProduct_eval_eq_zero _ _ hx,zero_mul]

theorem outside_jet (ht : Function.Injective t) (hs : t i ∈ S) (hm : m ≠ some i)
    (hu : u i = 0) (d : Row) : jetB (t i) (cleared p S t u m d) = 0 := by
  have he : eval (t i) (insertions p t u m) = 0 := by
    rw [insertions,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hm,hu])
  change eval (t i) (derivative (chargedCenterProduct _ * (_ * insertions p t u m))) = _
  simp only [derivative_mul,eval_add,eval_mul,he,
    chargedCenterProduct_eval_eq_zero _ _ (outside ht hs hm),mul_zero,zero_mul,add_zero]

theorem marked_value (p : ℕ) (S : Finset ℂ) (t u : Args r) (i : Fin r) (d : Row) :
    valueB (t i) (cleared p S t u (some i) d) =
      u i * (eval (t i) (chargedCenterProduct (omitPoint S t (some i))) *
        eval (t i) (insertions p t u (some i))) := by
  simp [valueB,cleared,JainA05RowProducts.leftMul,JainA05RowProducts.rightMul,plain,Algebra.smul_def]
  ring

end FQHEResearch.ChargedC02
