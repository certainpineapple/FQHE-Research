import FQHEResearch.ChargedDeltaFactor
import FQHEResearch.ChargedPhysicalLinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Eq8: b paired centers first, then all single centers. -/
def chargedB02GroupSize (b l : ℕ) (i : Fin l) : ℕ :=
  if i.val<b then 2 else 1

def chargedB02PaddedExponent {b c l : ℕ}
    (r : Fin b→Fin c) (i : Fin l) : ℕ :=
  if h : i.val<b then (r ⟨i.val,h⟩).val else 0

noncomputable def chargedB02Alternant {b c l : ℕ}
    (T : (Fin b→Fin c)→ℂ) : MvPolynomial (Fin l) ℂ :=
  ∑ r : Fin b→Fin c,
    MvPolynomial.monomial (chargedExponentVector (chargedB02PaddedExponent (l:=l) r)) (T r)

theorem chargedB02PaddedExponent_injective {b c l : ℕ} (hb : b≤l) :
    Function.Injective (chargedB02PaddedExponent (b:=b) (c:=c) (l:=l)) := by
  intro r t h
  funext i
  apply Fin.ext
  have he := congrFun h (Fin.castLE hb i)
  simpa [chargedB02PaddedExponent] using he

theorem chargedB02Alternant_coeff {b c l : ℕ} (hb : b≤l)
    (T : (Fin b→Fin c)→ℂ) (r : Fin b→Fin c) :
    MvPolynomial.coeff (chargedExponentVector (chargedB02PaddedExponent (l:=l) r))
      (chargedB02Alternant (l:=l) T)=T r := by
  classical
  simp only [chargedB02Alternant,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single r]
  · simp
  · intro t ht hne
    have he : chargedExponentVector (chargedB02PaddedExponent (l:=l) t)≠
        chargedExponentVector (chargedB02PaddedExponent (l:=l) r) := by
      intro h
      apply hne
      apply chargedB02PaddedExponent_injective hb
      exact Finsupp.equivFunOnFinite.symm.injective h
    simp [MvPolynomial.coeff_monomial,he,Ne.symm he]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem chargedB02Alternant_injective {b c l : ℕ} (hb : b≤l) :
    Function.Injective (chargedB02Alternant (b:=b) (c:=c) (l:=l)) := by
  intro T U h
  funext r
  rw [←chargedB02Alternant_coeff hb T r,h,chargedB02Alternant_coeff hb U r]

/-- Literal cross-center factor in original Eq8, including the filled
lowest-shell Vandermonde (the additional +1 in every exponent). -/
noncomputable def chargedB02QHCross (b l : ℕ) : MvPolynomial (Fin l) ℂ :=
  ∏ e ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun e=>e.1<e.2),
    (chargedDifference e.1 e.2)^(2*chargedB02GroupSize b l e.1*chargedB02GroupSize b l e.2+1)

theorem chargedB02QHCross_nonzero (b l : ℕ) :
    chargedB02QHCross b l≠0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin l) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ l
  unfold chargedB02QHCross
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  apply pow_ne_zero
  unfold chargedDifference
  exact sub_ne_zero.mpr (fun h=>(Finset.mem_filter.mp he).2.ne
    (MvPolynomial.X_injective h.symm))

noncomputable def chargedB02QHReadout {b c l : ℕ}
    (T : (Fin b→Fin c)→ℂ) : MvPolynomial (Fin l) ℂ :=
  chargedB02QHCross b l*chargedB02Alternant T

/-- Exact algebraic recovery after the actual Eq8 collision identity.
The complete physical collision identity is a separate theorem, not assumed here. -/
theorem chargedB02QHReadout_injective {b c l : ℕ} (hb : b≤l) :
    Function.Injective (chargedB02QHReadout (b:=b) (c:=c) (l:=l)) := by
  letI : NoZeroDivisors (MvPolynomial (Fin l) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ l
  intro T U h
  apply chargedB02Alternant_injective hb
  apply mul_left_cancel₀ (chargedB02QHCross_nonzero b l)
  exact h

/-- Literal arbitrary +d filling and paired/single center arithmetic. -/
theorem chargedB02_QH_count (n d : ℕ) (hd : 1≤d) (hnd : d≤n+1) :
    let b := n+1-d
    let l := n+d-1
    let c := n+d+1
    l+b=2*n ∧ b≤l ∧ 2*b+(2*d-2)=2*n ∧ b+(2*d-2)=l ∧ c-b=2*d := by
  dsimp
  omega

theorem chargedB02_QH_readout_physical_counts (n d : ℕ) (hd : 1≤d) (hnd : d≤n+1) :
    Function.Injective (chargedB02QHReadout (b:=n+1-d) (c:=n+d+1) (l:=n+d-1)) :=
  chargedB02QHReadout_injective ((chargedB02_QH_count n d hd hnd).2.1)

end FQHEResearch
