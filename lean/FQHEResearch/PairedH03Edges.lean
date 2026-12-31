import FQHEResearch.PairedH03Bins
import FQHEResearch.PairedH03Powers

/-! Pairwise nonassociated gaps for the four classes of variables. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

open JainA02Eq14Factors JainA02Eq15Product JainA02FiveShiftFactors

def emptyLabel (i : Fin q.A) : Labels q := .inl (.inl i)
def doubleLabel (i : Fin q.b) : Labels q := .inl (.inr i)
def singleLabel (i : Fin q.l) : Labels q := .inr (.inl i)
def freeLabel (i : Fin q.v) : Labels q := .inr (.inr i)

abbrev Gap (q : Shape) := CenterEdge q.b ⊕ CenterEdge q.l ⊕
  Fin q.b × Fin q.l ⊕ Fin q.A × Fin q.b ⊕ Fin q.A × Fin q.l ⊕
  Fin q.A × Fin q.v ⊕ Fin q.l × Fin q.v

def ends : Gap q → Labels q × Labels q
  | .inl e => (doubleLabel e.val.1,doubleLabel e.val.2)
  | .inr (.inl e) => (singleLabel e.val.1,singleLabel e.val.2)
  | .inr (.inr (.inl e)) => (doubleLabel e.1,singleLabel e.2)
  | .inr (.inr (.inr (.inl e))) => (emptyLabel e.1,doubleLabel e.2)
  | .inr (.inr (.inr (.inr (.inl e)))) => (emptyLabel e.1,singleLabel e.2)
  | .inr (.inr (.inr (.inr (.inr (.inl e))))) => (emptyLabel e.1,freeLabel e.2)
  | .inr (.inr (.inr (.inr (.inr (.inr e))))) => (singleLabel e.1,freeLabel e.2)

def gapPower (χ : ℕ) : Gap q → ℕ
  | .inl _ => 2+2*χ
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 2+χ
  | .inr (.inr (.inr (.inl _))) => 3
  | _ => 1

def position : Labels q → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr i) => q.A+i.val
  | .inr (.inl i) => q.A+q.b+i.val
  | .inr (.inr i) => q.A+q.b+q.l+i.val

theorem ends_sorted (e : Gap q) : position (ends e).1 < position (ends e).2 := by
  rcases e with e|e|e|e|e|e|e <;>
    simp only [ends,position,emptyLabel,doubleLabel,singleLabel,freeLabel]
  · have := e.prop; omega
  · have := e.prop; omega
  all_goals omega

theorem ends_ne (e : Gap q) : (ends e).1 ≠ (ends e).2 :=
  fun h => (ends_sorted e).ne (congrArg position h)

theorem ends_inj : Function.Injective (ends (q:=q)) := by
  rintro (e|e|e|e|e|e|e) (f|f|f|f|f|f|f) h <;>
    simp [ends,emptyLabel,doubleLabel,singleLabel,freeLabel] at h ⊢
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact Subtype.ext (Prod.ext h.1 h.2)
  all_goals exact Prod.ext h.1 h.2

def gap (e : Gap q) : MvPolynomial (Labels q) ℂ := X (ends e).2-X (ends e).1

def extraFactor (q : Shape) (χ : ℕ) := ∏ e : Gap q, gap e ^ gapPower χ e

theorem gaps_dvd {F : MvPolynomial (Labels q) ℂ} {χ : ℕ}
    (h : ∀ e : Gap q, gap e ^ gapPower χ e ∣ F) : extraFactor q χ ∣ F := by
  letI := poly_domain (Labels q)
  letI : IsDomain (MvPolynomial (Labels q) ℂ) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  apply variable_prime_powers
  · exact fun e _ => generic_diff_prime _ _ (ends_ne e)
  · intro e _ f _ hne
    apply generic_distinct_not_dvd _ _ _ _ (ends_ne e) (ends_ne f)
    · rintro ⟨h₁,h₂⟩
      exact hne (ends_inj (Prod.ext h₁ h₂))
    · rintro ⟨h₁,h₂⟩
      have he := ends_sorted e
      rw [h₁,h₂] at he
      exact not_lt_of_ge he.le (ends_sorted f)
  exact fun e _ => h e

end FQHEResearch.PairedH03
