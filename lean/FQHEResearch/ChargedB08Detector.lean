import FQHEResearch.ChargedB08Tower
import FQHEResearch.ChargedB05Reader

/-! Triangular electronic readout of all the one-row descendants.
The readout kills the entire lower two-level space as well as every
earlier descendant. The last available step uses B01 at equality. -/

namespace FQHEResearch.Promotion
open Exciton JainA05LocalRows

variable {p m q j d : ℕ}

theorem shell_mono (h : m ≤ d) : Shell p m q ≤ Shell p d q := by
  induction d, h using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact fun R hR => next_shell (ih hR)

theorem query_head (l : Fin q → Promotion.Op →ₗ[ℂ] ℂ) (T : Fin q → Promotion.Op)
    (r : Promotion.Op) (hT : ∀ i, T i ∈ Shell p m q) :
    (Matrix.of fun i k => queries (m+j) l k (head r T i)).det =
      -(r.2.coeff (m+j+3)) * (Matrix.of fun i k => l k (T i)).det := by
  have h (i) : queries (m+j) l 0 (T i) = 0 := by
    rw [queries,Fin.cons_zero,LinearMap.neg_apply,Btest_apply,(hT i).2.1 _ (by omega),neg_zero]
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Matrix.of_apply,head_succ,h,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    head_zero,Fin.val_zero,pow_zero,one_mul]
  rw [show queries (m+j) l 0 r = -(r.2.coeff (m+j+3)) by
    rw [queries,Fin.cons_zero,LinearMap.neg_apply,Btest_apply]]
  congr 2

theorem tail_bounds {r : Promotion.Op} (h : Subleading (p*q) m j r) :
    r ∈ Shell p (m+j+1) q ∧ r.2.coeff (m+j+3) = 0 := by
  obtain ⟨t,⟨ht,rfl⟩|⟨ht,rfl⟩⟩ := h
  · exact ⟨e_low _ (by omega),by simp [a,e]⟩
  · exact ⟨shell_mono (by omega) (b_high (p*q) (m+t)),
      by simp [b,Polynomial.coeff_X_pow,ht.ne']⟩

theorem detect (hp : 1 ≤ p) (hj : m+j+5 ≤ q+1)
    (l : Fin q → Promotion.Op →ₗ[ℂ] ℂ) :
    ∃ L : State q →ₗ[ℂ] ℂ, ordinary p m q ≤ LinearMap.ker L ∧
      (∀ T : Fin q → Promotion.Op, (∀ i, InK (p*q) m (T i)) →
        L (tower p m T j) = factor j * (Matrix.of fun i k => l k (T i)).det) ∧
      ∀ t < j, ∀ T : Fin q → Promotion.Op, (∀ i, InK (p*q) m (T i)) →
        L (tower p m T t) = 0 := by
  obtain ⟨L,hL⟩ := read_minor (p:=p) (m:=m+j+1) hp (by omega) (queries (m+j) l)
  have hP : 1 ≤ p*q := Nat.mul_pos hp (by omega)
  have hr : rest p m q j ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,T,h,hT,rfl⟩
    obtain ⟨h₁,h₂⟩ := tail_bounds h
    change L _ = 0
    rw [hL _ (head_low h₁ (fun i => shell_mono (by omega) (hT i))),
      query_head l T r hT,h₂,neg_zero,zero_mul]
  refine ⟨L,ordinary_le hp (by omega) _ ?_,?_,?_⟩
  · intro R hR
    rw [LinearMap.mem_ker,hL _ (fun i => shell_mono (by omega) (hR i)),
      Matrix.det_succ_column_zero]
    apply Finset.sum_eq_zero
    intro i _
    rw [Matrix.of_apply,queries,Fin.cons_zero,LinearMap.neg_apply,Btest_apply,
      (hR i).2.1 _ (by omega),neg_zero,mul_zero,zero_mul]
  · intro T hT
    have hv := hr (leading hP hT j)
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,topDet,
      hL _ (head_low (b_high _ _) (fun i => shell_mono (by omega) (hT i).low)),
      query_head l T _ (fun i => (hT i).low)] at hv
    simpa [b] using sub_eq_zero.mp hv
  · intro t ht T hT
    apply hr
    have hf := rest_mono (p:=p) (m:=m) (q:=q) ht.le (leading hP hT t)
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _
      (rest_mem ⟨t,Or.inr ⟨ht,rfl⟩⟩ (fun i => (hT i).low)))).mp hf

end FQHEResearch.Promotion
