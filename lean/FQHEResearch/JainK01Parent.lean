import FQHEResearch.JainK01Readout

/-! Paper II, (II.3) and the inclusion of the projected state
in both kernels of (II.4). Here k indexes a group of k+1 particles. -/

namespace FQHEResearch.JainK01Parent
open FQHEResearch
open JainK01Tensor JainK01Projection JainK01Allowed JainK01Readout
open JainA02PhysicalHilbert JainA06 JainA09Average JainA09Orbit JainA09Tensor
open JainA09Coefficients JainA09Pole

variable {N n M p : ℕ}

noncomputable def term (k p t : ℕ) (S : Finset (Index N)) : H N M →ₗ[ℂ] H N M :=
  if h : S.card = k+1 then averaged (frame S h) p t else 0

noncomputable def B (k p t : ℕ) : H N M →ₗ[ℂ] H N M :=
  ∑ S : Finset (Index N), term k p t S

theorem term_nonneg (k p t : ℕ) (S : Finset (Index N)) (x : H N M) :
    0 ≤ (@inner ℂ _ _ x (term k p t S x)).re := by
  unfold term
  split
  · exact twirl_nonneg _ _ _
  · simp

theorem form_nonneg (k p t : ℕ) (x : H N M) : 0 ≤ (@inner ℂ _ _ x (B k p t x)).re := by
  rw [B,LinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact Finset.sum_nonneg fun S _ => term_nonneg _ _ _ S _

theorem term_zero_of_form (k p t : ℕ) (x : H N M)
    (hz : (@inner ℂ _ _ x (B k p t x)).re = 0) (S : Finset (Index N)) :
    term k p t S x = 0 := by
  have h := Finset.single_le_sum (fun T (_ : T ∈ Finset.univ) => term_nonneg k p t T x)
    (Finset.mem_univ S)
  rw [← Complex.re_sum,← inner_sum,← LinearMap.sum_apply] at h
  have he := le_antisymm (h.trans_eq hz) (term_nonneg k p t S x)
  unfold term at he ⊢
  by_cases hs : S.card = k+1
  · rw [dif_pos hs] at he ⊢
    exact twirl_form_zero _ _ _ he
  · rw [dif_neg hs]
    rfl

theorem B_zero (k p t : ℕ) (x : H N M) :
    B k p t x = 0 ↔ ∀ S : Finset (Index N), term k p t S x = 0 := by
  constructor
  · intro h
    exact term_zero_of_form _ _ _ x (by rw [h,inner_zero_right,Complex.zero_re])
  · intro h
    rw [B,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun S _ => h S

/-- (II.3), retaining the complete Euclidean coefficient space. -/
theorem B_iff (k p t : ℕ) (x : H N M) :
    B k p t x = 0 ↔ ∀ (S : Finset (Index N)) (h : S.card = k+1)
      (g : GroupAt (cluster (frame S h)) M) v,
      polynomial k M (pole Finset.univ t
        (sliceH (frame S h) v (act (cluster (frame S h)) g x))) ∈ D k p t := by
  rw [B_zero]
  apply forall_congr'
  intro S
  by_cases h : S.card = k+1
  · rw [term,dif_pos h,averaged_zero]
    exact ⟨fun H _ => H,fun H => H h⟩
  · rw [term,dif_neg h]
    exact ⟨fun _ hs => (h hs).elim,fun _ => rfl⟩

theorem wave_zero (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) (k t : ℕ) :
    B k p t (physicalEquiv _ _ (wave s p)) = 0 := by
  rw [B_zero]
  intro S
  unfold term
  split
  · exact wave_averaged _ s hn hp t
  · rfl

theorem ten_zero (s : Shell N n) (hn : 4 ≤ n) :
    B 9 2 95 (physicalEquiv _ _ (wave s 2)) = 0 :=
  wave_zero s (by omega) (by decide) 9 95

theorem combined_zero (s : Shell N n) (hn : 3 ≤ n) :
    (B 9 2 95 + B 8 2 72 : H N (flux n 2) →ₗ[ℂ] H N (flux n 2)) (physicalEquiv _ _ (wave s 2)) = 0 := by
  rw [LinearMap.add_apply,wave_zero s hn (by decide),wave_zero s hn (by decide),add_zero]

end FQHEResearch.JainK01Parent
