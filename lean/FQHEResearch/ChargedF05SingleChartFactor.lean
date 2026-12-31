import FQHEResearch.ChargedF05SymbolicPairCharts
import FQHEResearch.JainA02Eq14Symmetry
import Mathlib.Algebra.MvPolynomial.Funext

/-! If the largest two-pair read vanishes, the single-pair chart
has precisely the known grouped Vandermonde factor. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA05PairMap JainA05PairResidual JainA05LocalKernel
open JainA02CompactEq14 JainA02FiveShiftFactors JainA02Eq14Symmetry
open JainA05SingleLift

variable {s n p : ℕ}

theorem eval_specializeChart {k s : ℕ} (x : Fin k ⊕ Fin s → ℂ) (F : RPoly k s) :
    eval (x ∘ Sum.inr) (specializeChart (x ∘ Sum.inl) F) = eval x F := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [specializeChart]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF]
    congr 1
    cases i <;> simp [specializeChart]

/-- Numeric distinct centers already detect symbolic two-pair
vanishing. Multiply by their difference to include the diagonal;
polynomial funext and cancellation then imply exact zero. -/
theorem doubleChart_zero {Q : V (s+4)}
    (h : ∀ u v : ℂ, u ≠ v →
      chargedPairSpecialize s v (chargedPairSpecialize (s+2) u Q) = 0) :
    rename (doubleChart s) Q = 0 := by
  have he : (X (.inl (1:Fin 2)) - X (.inl 0) : RPoly 2 s) *
      rename (doubleChart s) Q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_sub,eval_X,eval_X,map_zero]
    by_cases hh : x (.inl (0:Fin 2)) = x (.inl 1)
    · rw [hh,sub_self,zero_mul]
    · rw [← eval_specializeChart x, specialize_double]
      change (x (.inl (1:Fin 2))-x (.inl 0)) *
        eval (x ∘ Sum.inr) (chargedPairSpecialize s (x (.inl 1))
          (chargedPairSpecialize (s+2) (x (.inl 0)) Q)) = 0
      rw [h _ _ hh,map_zero,mul_zero]
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by
      intro e
      exact (by decide : (1 : Fin 2) ≠ 0) (Sum.inl.inj e))))

theorem twoInput_ne (p : ℕ) {u v : ℂ} (h : u ≠ v) :
    twoInput (n:=n) p u v ≠ 0 := by
  unfold twoInput cross
  refine mul_ne_zero ?_ (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (pinned_ne _ _)) (pow_ne_zero _ (pinned_ne _ _)))
    (pow_ne_zero _ (delta_ne _)))
  exact C_ne_zero.mpr (pow_ne_zero _ (sub_ne_zero.mpr h.symm))

theorem twoRead_zero_chart (hp : 1 ≤ p) {Q : P (n+4)}
    (h : ∀ u v : ℂ, u ≠ v →
      twoRead (n:=n) p u v (chargedVandermonde^(p-1)*Q) = 0) :
    rename (doubleChart (n+1)) Q = 0 := by
  apply doubleChart_zero
  intro u v huv
  have he := h u v huv
  rw [read_two] at he
  have hf : ((p-1).factorial : ℂ)^2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [smul_eq_zero,or_iff_right hf] at he
  exact (mul_eq_zero.mp he).resolve_left (twoInput_ne _ huv)

theorem singleChart_merge {Q : P (s+3)} (hQ : Residual Q)
    (hz : rename (doubleChart s) Q = 0)
    (i j : Fin (s+2)) (hij : i ≠ j) :
    rename (collapseAny (Sum.inr i) (Sum.inr j))
      (rename (singleChart (s+2)) Q) = 0 := by
  obtain ⟨σ,h₀,h₁⟩ := send_two (show (0 : Fin (s+2)) ≠ 1 by simp) hij
  let g : Fin 1 ⊕ Fin (s+2) → Fin 1 ⊕ Fin (s+2) :=
    collapseAny (.inr i) (.inr j)
  let d : Fin 2 ⊕ Fin s → Fin 1 ⊕ Fin (s+2) :=
    Sum.elim (Fin.cases (.inl 0) (fun _ => .inr i))
      (fun t => g (.inr (σ t.succ.succ)))
  have hi : g (.inr i) = .inr i := by simp [g,collapseAny,hij]
  have hj : g (.inr j) = .inr i := by simp [g,collapseAny]
  have ha : g (.inl 0) = .inl 0 := rfl
  have he : (g ∘ Sum.map id σ) ∘ singleChart (s+2) = d ∘ doubleChart s := by
    funext a
    refine Fin.cases ?_ (fun b => Fin.cases ?_ (fun c =>
      Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) c) b) a
    · simp [singleChart,doubleChart,d,ha]
    · simp [singleChart,doubleChart,d,ha]
    · change g (.inr (σ 0)) = .inr i
      rw [h₀,hi]
    · change g (.inr (σ 1)) = .inr i
      rw [h₁,hj]
    · simp [singleChart,doubleChart,d]
  rw [← singleChart_sym hQ σ,rename_rename,rename_rename]
  change rename ((g ∘ Sum.map id σ) ∘ singleChart (s+2)) Q = 0
  rw [he,← rename_rename,hz,map_zero]

/-- The general one-pair layer factor follows from the actual
triple/fourth contact constraints and vanishing of the two-pair layer.
The remaining symbolic table is symmetric in all free singletons. -/
theorem singleChart_factor {Q : P (s+3)} (hQ : Residual Q)
    (hz : rename (doubleChart s) Q = 0) :
    ∃ T : RPoly 1 (s+2),
      rename (singleChart (s+2)) Q = Eq14GroupedFactor 1 (s+2) * T ∧
      ∀ σ : Equiv.Perm (Fin (s+2)), rename (Sum.map id σ) T = T := by
  by_cases hm : rename (singleChart (s+2)) Q = 0
  · exact ⟨0,by rw [hm,mul_zero],fun _ => map_zero _⟩
  have hsym (a b : Fin (s+2)) :
      rename (Equiv.swap (Sum.inr a) (Sum.inr b))
        (rename (singleChart (s+2)) Q) = rename (singleChart (s+2)) Q := by
    have he : (Equiv.swap (Sum.inr a) (Sum.inr b) :
        Fin 1 ⊕ Fin (s+2) → Fin 1 ⊕ Fin (s+2)) = Sum.map id (Equiv.swap a b) := by
      funext i
      rcases i with i|i <;> simp [Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [he,singleChart_sym hQ]
  obtain ⟨T,hT⟩ := paired_dvd (singleChart_paired (s+2)) hQ (singleChart_merge hQ hz) hsym
  refine ⟨T,hT,fun σ => ?_⟩
  have hn : Eq14GroupedFactor 1 (s+2) ≠ 0 := fun h => hm (by rw [hT,h,zero_mul])
  have he := singleChart_sym hQ σ
  rw [hT,map_mul,Eq14_singleton_sym] at he
  exact mul_left_cancel₀ hn he

end FQHEResearch.OrbitalWindow.Mark
