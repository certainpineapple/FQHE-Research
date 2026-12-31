import FQHEResearch.ChargedB09Screen

/-! A rectangular set of integer pivots certifies complex rank. -/

namespace FQHEResearch.ChargedB09

variable {n : ℕ}

def HasPivot (U : Submodule ℂ (Fin n → ℂ)) (r j : ℕ) : Prop :=
  ∃ (v : Fin n → ℂ) (s : ℤ), v ∈ U ∧ s ≠ 0 ∧
    ∀ i : Fin n, i.val < r → v i = pivot j s i

theorem pivot_rank {U : Submodule ℂ (Fin n → ℂ)} {r : ℕ} (hr : r ≤ n)
    (h : ∀ j < r, HasPivot U r j) : r ≤ Module.finrank ℂ U := by
  choose v s hv hs he using fun j : Fin r => h j.val j.isLt
  let w := fun i => (⟨v i,hv i⟩ : U)
  have hi : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let t := Fin.castLE hr i
    have ht : t.val < r := i.isLt
    have hz := congrFun hc t
    rw [Finset.sum_apply, Finset.sum_eq_single i] at hz
    · rw [Pi.smul_apply, he i t ht, pivot, if_pos (by simp [t]), Pi.zero_apply,smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hs i)
    · intro j _ hji
      rw [Pi.smul_apply, he j t ht, pivot, if_neg, smul_zero]
      simpa [t, Fin.val_inj] using Ne.symm hji
    · simp
  have hw : LinearIndependent ℂ w := LinearIndependent.of_comp U.subtype hi
  simpa using hw.fintype_card_le_finrank

theorem pivot_solo {S : Screen} {r j : ℕ} {s : ℤ} {v : Row} {T P : MatrixRows}
    (hs : s ≠ 0) (hh : Highest 2 (ket ℂ v)) (hw : Supported 2 1 S.spin (ket ℂ v))
    (ht : matrix (single 2) S.tests = T) (hp : S.points.map (single 2) = P)
    (hz : checkPivot S.n S.n 0 T [] v [] = true)
    (he : checkPivot r j s P [] v [] = true) :
    HasPivot (S.survivors 2) r j := by
  have h := S.admitted (by decide : 2 ≤ 2) le_rfl hh hw
  change (evaluate S.n (matrix (single 2) S.tests) (ket ℂ v),
    evaluate S.d (S.points.map (single 2)) (ket ℂ v)) ∈ _ at h
  rw [ht,hp] at h
  refine ⟨_,s,S.mem h (solo_silent hz),hs,?_⟩
  intro i hi
  exact solo_pivot he le_rfl (⟨i.val,hi⟩ : Fin r)

end FQHEResearch.ChargedB09
