import FQHEResearch.ChargedB06Holes

/-! Evaluate each occupied Slater determinant on the ordered dual
columns. These tests give a Kronecker matrix for every choice of lifts. -/

namespace FQHEResearch.ChargedB06.Shell
open Matrix

noncomputable def matrix (C : Lift) (s : Holes) : Matrix (Fin 8) Slot ℂ :=
  fun i => row C (tuple s i)

noncomputable def wedge (C : Lift) (s : Holes) : chargedLiteralExterior 3 8 :=
  chargedB02Wedge (m := 3) (q := 7) (matrix C s)

noncomputable def testWedge (C : Lift) (s : Holes) : chargedLiteralExterior 3 8 →ₗ[ℂ] ℂ where
  toFun v := chargedB02CovectorEval (fun i => dual C (tuple s i))
    (chargedLiteralExteriorTensorEquiv 3 8 v).val
  map_add' v w := by
    simp [chargedB02CovectorEval_explicit, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [chargedB02CovectorEval_explicit, mul_assoc, Finset.mul_sum]

private theorem absent {s t : Holes} (h : s ≠ t) :
    ∃ j, ∀ i, tuple t i ≠ tuple s j := by
  have hn : ¬occupied s ⊆ occupied t := by
    intro hs
    have he := Finset.eq_of_subset_of_card_le hs (by rw [occupied_card, occupied_card])
    apply h
    apply missing_injective
    exact compl_injective he
  obtain ⟨a,ha,hb⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj⟩ := (order s).surjective ⟨a,ha⟩
  refine ⟨j, fun i hi => hb ?_⟩
  have he : tuple s j = a := congrArg Subtype.val hj
  rw [← he, ← hi]
  exact (order t i).property

private theorem pairing {n : ℕ} (C : Lift) (v w : Fin n → Orbital) :
    chargedB02CovectorEval (fun j => dual C (v j))
      (chargedWedgeTensor (fun i => row C (w i))) =
      (Matrix.of (fun i j => if w i = v j then (1:ℂ) else 0)).det := by
  refine (chargedB02CovectorEval_wedge _ _).trans (congrArg Matrix.det ?_)
  ext i j
  exact duality C (w i) (v j)

private theorem det_same {n : ℕ} (v : Fin n → Orbital) (hv : Function.Injective v) :
    (Matrix.of (fun i j => if v i = v j then (1:ℂ) else 0)).det = 1 := by
  suffices Matrix.of (fun i j => if v i = v j then (1:ℂ) else 0) = 1 by
    exact (congrArg Matrix.det this).trans Matrix.det_one
  ext i j
  simp only [Matrix.of_apply, hv.eq_iff, Matrix.one_apply]

private theorem det_miss {n : ℕ} (v w : Fin n → Orbital) (h : ∃ j, ∀ i, w i ≠ v j) :
    (Matrix.of (fun i j => if w i = v j then (1:ℂ) else 0)).det = 0 := by
  obtain ⟨j,hj⟩ := h
  exact Matrix.det_eq_zero_of_column_eq_zero j (fun i => if_neg (hj i))

theorem testWedge_apply (C : Lift) (s t : Holes) :
    testWedge C s (wedge C t) = if s=t then 1 else 0 := by
  have ht : chargedLiteralExteriorTensorEquiv 3 8 (wedge C t) =
      ⟨chargedWedgeTensor (matrix C t), chargedWedgeTensor_alt _⟩ :=
    (chargedLiteralExteriorTensorEquiv 3 8).apply_symm_apply _
  change chargedB02CovectorEval (fun i => dual C (tuple s i))
    (chargedLiteralExteriorTensorEquiv 3 8 (wedge C t)).val = _
  rw [ht]
  dsimp only [matrix]
  refine (pairing C (tuple s) (tuple t)).trans ?_
  by_cases h : s=t
  · subst t
    exact (det_same _ (tuple_injective s)).trans (if_pos rfl).symm
  · exact (det_miss _ _ (absent h)).trans (if_neg h).symm

theorem wedge_independent (C : Lift) : LinearIndependent ℂ (wedge C) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro x hx s
  have he := congrArg (testWedge C s) hx
  simp only [map_sum, map_smul, map_zero, testWedge_apply, smul_eq_mul] at he
  rw [Finset.sum_eq_single s] at he
  · simpa using he
  · intro t _ ht
    rw [if_neg ht.symm, mul_zero]
  · simp

noncomputable def projected (p : ℕ) (C : Lift) (s : Holes) :=
  chargedPowerActualProjection p 3 7 (wedge C s)

theorem projected_independent (p : ℕ) (hp : 1 ≤ p) (C : Lift) :
    LinearIndependent ℂ (projected p C) := by
  have hi : Function.Injective (chargedPowerActualLinear p 3 7) := by
    intro u v h
    exact chargedPowerActualProjection_injective p 3 7 hp (by decide)
      (by simpa only [chargedPowerActualLinear_eq] using h)
  simpa only [Function.comp_def, chargedPowerActualLinear_eq, projected] using
    (wedge_independent C).map' _ (LinearMap.ker_eq_bot.mpr hi)

end FQHEResearch.ChargedB06.Shell
