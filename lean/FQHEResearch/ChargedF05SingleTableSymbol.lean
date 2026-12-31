import FQHEResearch.ChargedF05SingleChartFactor
import FQHEResearch.ChargedF05Symmetric

/-! A singleton-symmetric symbolic one-center table can be encoded
by the very same Mark.Symbol used in the actual single-table ladder.
No assumed representability of arbitrary parameter-dependent families. -/
open MvPolynomial Equiv Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02GroupingShiftBridge

variable {s : ℕ}

def singletonAverage (F : RPoly 1 s) : RPoly 1 s :=
  ∑ σ : Perm (Fin s), rename (Sum.map id σ) F

theorem specializeChart_rename (q : Chart 1 0) (σ : Perm (Fin s)) (F : RPoly 1 s) :
    specializeChart q.w (rename (Sum.map id σ) F) =
      rename σ (specializeChart q.w F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [specializeChart]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,rename_X]
    congr 1
    cases i <;> simp [specializeChart]

theorem specializeChart_average (q : Chart 1 0) (F : RPoly 1 s) :
    specializeChart q.w (singletonAverage F) =
      average (specializeChart q.w F) := by
  simp only [singletonAverage,average,map_sum,specializeChart_rename]

theorem realize_free_symbol (q : Chart 1 0) (F : MvPolynomial ℕ ℂ) :
    realize q s (rename (Sum.inr : ℕ → Fin 1 ⊕ ℕ) F) = realizeFree s F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [realize,realizeFree]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,rename_X]
    simp [realize,realizeFree]

theorem specialize_symbolic_monomial (q : Chart 1 0)
    (d : (Fin 1 ⊕ Fin s) →₀ ℕ) (a : ℂ) :
    specializeChart q.w (monomial d a) =
      C (a*q.w 0 ^ d (.inl 0)) *
        monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin s => d (.inr i))) 1 := by
  rw [specializeChart,aeval_monomial]
  simp only [algebraMap_eq,monomial_eq,map_one,one_mul]
  rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fintype.prod_sum_type,Fin.prod_univ_one,Sum.elim_inl,Sum.elim_inr,
    Finsupp.equivFunOnFinite_symm_apply_toFun,map_mul,map_pow]
  ring

theorem average_symbol_exists (F : RPoly 1 s) :
    ∃ H : Symbol 1, ∀ q : Chart 1 0,
      specializeChart q.w (singletonAverage F) = realize q s H := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨H,hH⟩ := hF
    obtain ⟨K,hK⟩ := hG
    refine ⟨H+K,fun q => ?_⟩
    simp only [singletonAverage,map_add,Finset.sum_add_distrib] at hH hK ⊢
    rw [hH,hK]
  | monomial d a =>
    let B : V s := monomial (Finsupp.equivFunOnFinite.symm
      (fun i : Fin s => d (.inr i))) 1
    obtain ⟨G,hG⟩ := realizeFree_exists (average B) (avg_sym B)
    let H : Symbol 1 := C a * X (.inl 0) ^ d (.inl 0) *
      rename (Sum.inr : ℕ → Fin 1 ⊕ ℕ) G
    refine ⟨H,fun q => ?_⟩
    rw [specializeChart_average,specialize_symbolic_monomial]
    change average (C (a*q.w 0 ^ d (.inl 0))*B) = _
    rw [show average (C (a*q.w 0 ^ d (.inl 0))*B) =
        C (a*q.w 0 ^ d (.inl 0))*average B by
      simp only [average,map_mul,rename_C,Finset.mul_sum]]
    simp only [H,map_mul,map_pow,realize_free_symbol,hG]
    simp only [realize,aeval_C,aeval_X,Sum.elim_inl,algebraMap_eq]

theorem single_table_symbol_exists (F : RPoly 1 s)
    (hF : ∀ σ : Perm (Fin s), rename (Sum.map id σ) F = F) :
    ∃ H : Symbol 1, ∀ q : Chart 1 0, specializeChart q.w F = realize q s H := by
  obtain ⟨G,hG⟩ := average_symbol_exists F
  let a : ℂ := Fintype.card (Perm (Fin s))
  have ha : a ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : singletonAverage F = a • F := by
    simp only [singletonAverage,hF,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,a]
  refine ⟨a⁻¹ • G,fun q => ?_⟩
  have hh := hG q
  rw [he,smul_eq_C_mul,map_mul] at hh
  have hc : specializeChart q.w (C a : RPoly 1 s) = C a := by
    simp [specializeChart]
  rw [hc] at hh
  have hR : realize q s (a⁻¹ • G) = C (a⁻¹) * realize q s G := by
    rw [smul_eq_C_mul,map_mul]
    simp [realize]
  rw [hR,← hh,← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]

end FQHEResearch.OrbitalWindow.Mark
