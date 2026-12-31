import FQHEResearch.StaticD06Observations

/-! A labelled sector has inter-pair occupation M+4−q−r. The
physical internal degrees q−2 and r−2 may be negative. A missing
guiding monomial has coefficient zero. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

abbrev Cell := Spin → Spin → ℂ

def readCell (e : Edge) (M q r : ℕ) (F : Wave 4) : Cell := fun b c =>
  if 2 ≤ q + arity b ∧ 2 ≤ r + arity c then
    rawCoeff e (M+4-q-r) (q+arity b-2) (r+arity c-2) (F (pattern e b c))
  else 0

def spectator (r : ℕ) (c : Spin) : ℝ :=
  if 2 ≤ r + arity c then oscillatorWeight 1 (r+arity c-2) else 0

def cellCost (p M q r : ℕ) (z : Cell) : ℝ :=
  (oscillatorWeight 0 (M+4-q-r) : ℝ) *
    ∑ c, spectator r c * spinEnergy p q (fun b => z b c)

theorem cell_nonneg (p M q r : ℕ) (z : Cell) : 0 ≤ cellCost p M q r z := by
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun c _ =>
    mul_nonneg ?_ (spinEnergy_nonneg _ _ _))
  unfold spectator
  split <;> positivity

theorem cell_zero (p M q r : ℕ) : cellCost p M q r 0 = 0 := by
  have h (c : Spin) : (fun b => (0 : Cell) b c) = 0 := rfl
  simp only [cellCost,h,spinEnergy_zero,mul_zero,Finset.sum_const_zero]

theorem cell_cutoff {p q : ℕ} (h : p+2 ≤ q) (M r : ℕ) (z : Cell) :
    cellCost p M q r z = 0 := by
  simp [cellCost,spinEnergy_cutoff h]

theorem rawCoeff_other (e : Edge) (n j k : ℕ) (f : P 4) :
    rawCoeff (opposite e) n k j f = rawCoeff e n j k f := by
  have ho : order (opposite e) k j = order e j k := by
    unfold opposite order
    dsimp only
    split_ifs <;> first | rfl | omega
  rw [rawCoeff,rawCoeff,directed,directed,chart_opposite,ho,
    show j+n+k = k+n+j by omega,← weight_order (opposite e) n k j,ho,weight_order]

theorem cell_other (e : Edge) (M q r : ℕ) (F : Wave 4) (b c : Spin) :
    readCell (opposite e) M r q F c b = readCell e M q r F b c := by
  simp only [readCell,pattern_reverse,rawCoeff_other,show M+4-r-q = M+4-q-r by omega,
    and_comm (a := 2 ≤ r+arity c)]

theorem component_cell (e : Edge) (M q r : ℕ) (F : Wave 4) (c b : Spin)
    (hc : 2 ≤ r + arity c) :
    rawCoeff e (M+4-q-r) 0 (r+arity c-2) (component e q c b F) =
      readCell e M q r F b c := by
  rw [component,readCell]
  split_ifs <;> first | omega | rfl | (rw [LinearMap.comp_apply,rawCoeff_extract]; rfl) |
    simp [rawCoeff,pairing_zero]

theorem cell_output (e : Edge) (M q r : ℕ) (F : Wave 4) (c : Spin) (i : Channel)
    (hc : 2 ≤ r + arity c) :
    rawCoeff e (M+4-q-r) 0 (r+arity c-2) (outputRow e q c i F) =
      transform q (fun b => readCell e M q r F b c) i := by
  rw [output_read]
  simp_rw [component_cell e M q r F c _ hc]

end
end FQHEResearch.StaticD06
