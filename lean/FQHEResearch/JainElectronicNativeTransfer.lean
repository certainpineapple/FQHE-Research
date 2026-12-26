import FQHEResearch.JainElectronicSequentialSweep
import FQHEResearch.JainLocalTransfer
import FQHEResearch.JainSlaterWeightedSum

open scoped BigOperators
namespace FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicSequentialSweep
open FQHEResearch.JainElectronicLocalAggregation
open FQHEResearch.JainElectronicCountRegroup
open FQHEResearch.JainPairPrefix
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainSlaterWeightedSum

abbrev LocalChoice (q : ℕ) := Fin (q+1) × Bool
noncomputable def coord (q : ℕ) (a : LocalChoice q) : ℝ :=
  coordinate q a.1 a.2
noncomputable def signedLocalWeight (q : ℕ) (s : Bool) (a : LocalChoice q) : ℝ :=
  if allowed q s a.1 a.2 then signedCountWeight q a.1*
    (if a.2 then (-1 : ℝ) else 1) else 0

/-- Exact local finite sum over actual count + orientation choices. -/
theorem signedLocalWeight_sum (q : ℕ) (s : Bool) (F : ℝ → ℝ) :
    (∑ a : LocalChoice q,signedLocalWeight q s a*F (coord q a)) =
      localAggregate q s F := by
  classical
  rw [Fintype.sum_prod_type]
  unfold localAggregate
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : allowed q s k b <;> simp [signedLocalWeight,coord,h]

/-- The fixed endpoint in the original polynomial contributes
its actual derivative, plus the adjacent normalized bond. This
is the Eq.(9) endpoint contraction with factor q of the adjacent
minor left outside in the common global factor. -/
theorem nativeEndpoint (q : ℕ) (hq : 0<q) (v : ℝ) :
    (∑ a : LocalChoice q, signedLocalWeight q true a*
      ((q : ℝ)*coord q a*(1+coord q a+v))) =
      -((q : ℝ))*(parameter (q : ℝ)+2*v) := by
  rw [signedLocalWeight_sum q true (fun u => (q : ℝ)*u*(1+u+v)),localAggregate_S q hq]
  simp only [parameter]
  have hqR : (q : ℝ)≠0 := by exact_mod_cast hq.ne'
  field_simp [hqR]
  <;> ring

/-- The literal q-state internal weight; S_q is not S_2. -/
noncomputable def nativeWeight (q : ℕ) (s : Bool) (F : ℝ → ℝ) : ℝ :=
  (markedPairBlock q F).coeff (if s then 1 else 0)

/-- Exact sequential transfer for the actual q-dependent projected
coefficient, before changing the common pair factor to target p. -/
noncomputable def nativeSweep (q : ℕ) :
    (n : ℕ) → (Fin n → Bool) → (ℝ → ℝ) → ℝ → ℝ
  | 0,_,L,v => L v
  | n+1,s,L,v => nativeSweep q n (fun j => s j.succ)
      (fun y => nativeWeight q (s 0) (fun u => L u*(1+u+y))) v

theorem indexedSweep_is_native (q : ℕ) (hq : 0<q) (n : ℕ)
    (s : Fin n → Bool) (L : ℝ → ℝ) (v : ℝ) :
    indexedSweep (coord q) n (fun j => signedLocalWeight q (s j)) L v =
      nativeSweep q n s L v := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    simp only [indexedSweep,nativeSweep]
    rw [ih]
    congr 1
    funext y
    have he : (∑ b : LocalChoice q,
        signedLocalWeight q (s 0) b * L (coord q b)*(1+coord q b+y)) =
        ∑ b : LocalChoice q,signedLocalWeight q (s 0) b*
          (L (coord q b)*(1+coord q b+y)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [he,signedLocalWeight_sum q (s 0) (fun u => L u*(1+u+y)),localAggregate_marked q hq] <;> rfl

/-- This is the literal target-p local operation after the common
pair Vandermonde factor changes, with difference q-p. In physical
application the cross-pair saturation proof identifies it with
the actual remultiplied polynomial. -/
noncomputable def targetWeight (q p : ℕ) (s : Bool) (F : ℝ → ℝ) : ℝ :=
  nativeWeight q s F+if s then ((q : ℝ)-(p : ℝ))*nativeWeight q false F else 0

theorem targetWeight_two (q : ℕ) (hq : 0<q) (s : Bool) (F : ℝ → ℝ) :
    targetWeight q 2 s F=rsWeight (q : ℝ) s F := by
  cases s
  · simp [targetWeight,nativeWeight,rsWeight,markedPairBlock_R]
  · simpa [targetWeight,nativeWeight,physicalPairWeight] using physicalPairWeight_eq q hq true F

end FQHEResearch.JainElectronicNativeTransfer
