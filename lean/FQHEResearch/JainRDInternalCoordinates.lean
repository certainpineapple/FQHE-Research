import FQHEResearch.JainRDFluxInvariant
import FQHEResearch.JainA04OriginalDirect

open scoped BigOperators
namespace FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicNativeRows
open FQHEResearch.JainA04Original

/-- Extend/internal are true mutually inverse maps on physically
valid endpoint flags, rather than merely a one-way convention. -/
theorem extend_internal_inverse {k : ℕ} (s : Fin (k+2)→Bool)
    (hs : validWord (active k) s) : extendWord (internalWord s)=s := by
  funext i
  have hi := i.isLt
  by_cases h : 0 < i.val ∧ i.val < k+1
  · have he : Fin.castSucc (⟨i.val-1,by omega⟩ : Fin k).succ=i := by
      apply Fin.ext
      change i.val-1+1=i.val
      omega
    unfold extendWord internalWord
    rw [dif_pos h,he]
  · have ha : active k i=false := by unfold active; exact decide_eq_false h
    unfold extendWord
    rw [dif_neg h,hs i ha]

def internalEquiv (k : ℕ) :
    (Fin k→Bool) ≃ {s : Fin (k+2)→Bool // validWord (active k) s} where
  toFun s := ⟨extendWord s,extend_valid s⟩
  invFun s := internalWord s.val
  left_inv s := extend_internal s
  right_inv s := Subtype.ext (extend_internal_inverse s.val s.prop)

/-- Original local linear combination coefficients on each
actual internal R/S choice, with no endpoint flags present. -/
noncomputable def localRD (p : ℕ) (w s : Bool) : ℝ :=
  if w then (if s then 1 else (p:ℝ)+1)
  else (if s then 0 else 1)

theorem rdMix_internal_product (k p : ℕ) (w s : Fin k→Bool) :
    (∏ i : Fin (k+2),rdMix p (active k) (extendWord w) i (extendWord s i)) =
      ∏ i : Fin k,localRD p (w i) (s i) := by
  rw [Fin.prod_univ_castSucc,Fin.prod_univ_succ]
  have hL : (Fin.castSucc (0 : Fin (k+1)) : Fin (k+2))=0 := Fin.ext rfl
  rw [hL]
  have h0 : active k (0 : Fin (k+2))=false := by simp [active]
  have hN : active k (Fin.last (k+1))=false := by simp [active]
  have h0s := extend_valid s 0 h0
  have hNs := extend_valid s (Fin.last (k+1)) hN
  simp only [rdMix,h0,hN,h0s,hNs,Bool.false_eq_true,if_false,mul_one,one_mul]
  apply Finset.prod_congr rfl
  intro i _
  have ha : active k (Fin.castSucc i.succ)=true := by simp [active]
  have hw := congrFun (extend_internal w) i
  have hs := congrFun (extend_internal s) i
  change extendWord w (Fin.castSucc i.succ)=w i at hw
  change extendWord s (Fin.castSucc i.succ)=s i at hs
  simp [rdMix,localRD,ha,hw,hs]

/-- All physical R/D expansion coefficients are exactly a sum
over the internal words only. Every omitted global endpoint
flag has zero weight, so no term is dropped without proof. -/
theorem rdTransform_internal (k p : ℕ) (w : Fin k→Bool)
    (F : (Fin (k+2)→Bool)→ℝ) :
    rdTransform p (active k) (extendWord w) F=
      ∑ s : Fin k→Bool,(∏ i,localRD p (w i) (s i))*F (extendWord s) := by
  classical
  let P := fun s : Fin (k+2)→Bool=>validWord (active k) s
  let G := fun s : Fin (k+2)→Bool=>(∏ i,rdMix p (active k) (extendWord w) i (s i))*F s
  change (∑ s,G s)=_
  have he : (∑ s,G s)=∑ s∈Finset.univ.filter P,G s := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : P s
    · rw [if_pos hs]
    · have hz := rd_invalid_zero p (active k) (extendWord w) s hs
      rw [if_neg hs]
      simp [G,hz]
  rw [he,Finset.sum_subtype (p:=P) (Finset.univ.filter P) (by intro s; simp) G]
  rw [← (internalEquiv k).sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  change (∏ i,rdMix p (active k) (extendWord w) i (extendWord s i))*F (extendWord s)=_
  rw [rdMix_internal_product]

end FQHEResearch.JainRDInternalCoordinates
