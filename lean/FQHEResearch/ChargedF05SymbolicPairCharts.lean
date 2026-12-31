import FQHEResearch.ChargedF05ZeroReadLift
import FQHEResearch.JainA05PairResidual
import FQHEResearch.ChargedF03Layer

/-! Canonical symbolic paired charts for arbitrarily many remaining
singletons, preserving the exact physical slot order. -/
open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02RelativeIdeal JainA02FirstPairPhysical
open JainA05PairMap JainA05LocalKernel JainA02GroupingShiftBridge

def singleChart (s : ℕ) : Fin (s+2) → Fin 1 ⊕ Fin s :=
  Fin.cons (.inl 0) (Fin.cons (.inl 0) Sum.inr)

def doubleChart (s : ℕ) : Fin (s+4) → Fin 2 ⊕ Fin s :=
  Fin.cons (.inl 0) (Fin.cons (.inl 0)
    (Fin.cons (.inl 1) (Fin.cons (.inl 1) Sum.inr)))

theorem singleChart_paired (s : ℕ) :
    Paired (q:=s+1) (singleChart s) := by
  constructor
  · intro a
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    have he : preFiber (singleChart s) (.inl 0) = {0,1} := by
      ext i
      simp only [preFiber,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp [singleChart]
      · simp [singleChart]
      · simp [singleChart]
        intro e
        have hh := congrArg Fin.val e
        change k.val+1+1 = 1 % (s+2) at hh
        rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
    rw [he]
    simp
  · intro t
    have he : preFiber (singleChart s) (.inr t) = {t.succ.succ} := by
      ext i
      simp only [preFiber,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_singleton]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · simp [singleChart]
        exact Ne.symm (Fin.succ_ne_zero _)
      · simp [singleChart]
        intro e
        have hh := congrArg Fin.val e
        change 1 % (s+2) = t.val+1+1 at hh
        rw [Nat.mod_eq_of_lt (by omega)] at hh
        omega
      · simp [singleChart]
    rw [he,Finset.card_singleton]

/-- Symbolic substitution of the k center coordinates by fixed
complex values, leaving every singleton variable in its original slot. -/
def specializeChart {k s : ℕ} (w : Fin k → ℂ) : RPoly k s →ₐ[ℂ] V s :=
  aeval (Sum.elim (fun i => C (w i)) X)

theorem specialize_single (s : ℕ) (w : ℂ) (F : V (s+2)) :
    specializeChart (s:=s) (fun _ : Fin 1 => w) (rename (singleChart s) F) =
      chargedPairSpecialize s w F := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [specializeChart,chargedPairSpecialize_C]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,rename_X]
    congr 1
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [specializeChart,singleChart,chargedPairSpecialize_X_zero]
    · simp [specializeChart,singleChart,chargedPairSpecialize_X_one]
    · simp [specializeChart,singleChart,chargedPairSpecialize_X_tail]

theorem specialize_double (s : ℕ) (w : Fin 2 → ℂ) (F : V (s+4)) :
    specializeChart (s:=s) w (rename (doubleChart s) F) =
      chargedPairSpecialize s (w 1) (chargedPairSpecialize (s+2) (w 0) F) := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [specializeChart,chargedPairSpecialize_C]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,map_mul,hF,rename_X]
    congr 1
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k =>
      Fin.cases ?_ (fun l => Fin.cases ?_ (fun t => ?_) l) k) j) i
    · simp [specializeChart,doubleChart,chargedPairSpecialize_X_zero,chargedPairSpecialize_C]
    · simp [specializeChart,doubleChart,chargedPairSpecialize_X_one,chargedPairSpecialize_C]
    · rw [chargedPairSpecialize_X_tail,chargedPairSpecialize_X_zero,specializeChart,aeval_X] <;> rfl
    · rw [chargedPairSpecialize_X_tail]
      change _ = chargedPairSpecialize s (w 1) (X (1 : Fin (s+2)))
      rw [chargedPairSpecialize_X_one,specializeChart,aeval_X] <;> rfl
    · simp [specializeChart,doubleChart,chargedPairSpecialize_X_tail]

theorem singleChart_sym {s : ℕ} {Q : P (s+1)} (hQ : Residual Q)
    (σ : Equiv.Perm (Fin s)) :
    rename (Sum.map id σ) (rename (singleChart s) Q) = rename (singleChart s) Q :=
  FQHEResearch.ManyHoles.symY_restriction hQ (singleChart_paired s) σ

end FQHEResearch.OrbitalWindow.Mark
