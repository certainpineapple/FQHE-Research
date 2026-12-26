import FQHEResearch.JainSixCommonSums

open scoped BigOperators
namespace FQHEResearch.JainSixDirectionPolynomials
open FQHEResearch.JainSixCommonSums
open MvPolynomial

/-- Native shifted minimum first-six degree. -/
def sixDegree (q : ℕ) : ℕ := 15*q+9

def totalDegree6 (d : Fin 6→₀ℕ) : ℕ := ∑ i,d i

noncomputable def exp6 (m : Fin 6→ℕ) : Fin 6→₀ℕ :=
  Finsupp.equivFunOnFinite.symm m

/-- The SAME two common native six coefficient functions
realized as true finite homogeneous six-variable polynomials.
Every first-six exponent at the minimum is included. -/
noncomputable def directionPoly (q : ℕ) (c e : ℝ) : MvPolynomial (Fin 6) ℝ :=
  ∑ m : Fin 6→Fin (sixDegree q+1),
    if (∑ i,(m i).val)=sixDegree q then
      monomial (exp6 (fun i=>(m i).val)) (commonLocalSum q (fun i=>(m i).val) c e)
    else 0

theorem exp6_injective : Function.Injective exp6 :=
  Finsupp.equivFunOnFinite.symm.injective

theorem exp6_apply (m : Fin 6→ℕ) (i : Fin 6) : exp6 m i=m i := rfl

theorem exp6_ofFinsupp (d : Fin 6→₀ℕ) : exp6 (fun i=>d i)=d := by
  ext i
  rfl

theorem directionPoly_coeff (q : ℕ) (c e : ℝ) (d : Fin 6→₀ℕ) :
    MvPolynomial.coeff d (directionPoly q c e)=
      if totalDegree6 d=sixDegree q then commonLocalSum q (fun i=>d i) c e else 0 := by
  classical
  unfold directionPoly
  simp only [MvPolynomial.coeff_sum]
  by_cases hd : totalDegree6 d=sixDegree q
  · let m : Fin 6→Fin (sixDegree q+1) :=
      fun i=>⟨d i,by
        have hi : d i≤totalDegree6 d := Finset.single_le_sum (fun j _=>Nat.zero_le (d j)) (Finset.mem_univ i)
        omega⟩
    have hm : (∑ i,(m i).val)=sixDegree q := hd
    have he : exp6 (fun i=>(m i).val)=d := exp6_ofFinsupp d
    rw [Finset.sum_eq_single m,if_pos hd]
    · simp [hm,he,MvPolynomial.coeff_monomial,m]
    · intro b _ hb
      have hne : exp6 (fun i=>(b i).val)≠d := by
        intro h
        have hfun := exp6_injective (h.trans he.symm)
        apply hb
        funext i
        apply Fin.ext
        exact congrFun hfun i
      by_cases hh : (∑ i,(b i).val)=sixDegree q <;>
        simp [hh,MvPolynomial.coeff_monomial,hne,Ne.symm hne]
    · intro hn
      exact (hn (Finset.mem_univ m)).elim
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : (∑ i,(m i).val)=sixDegree q
    · have he : exp6 (fun i=>(m i).val)≠d := by
        intro h
        apply hd
        have hh := congrArg totalDegree6 h
        change (∑ i,(m i).val)=totalDegree6 d at hh
        omega
      simp [hm,MvPolynomial.coeff_monomial,he,Ne.symm he]
    · simp [hm]

theorem directionPoly_homogeneous (q : ℕ) (c e : ℝ) (d : Fin 6→₀ℕ)
    (hd : MvPolynomial.coeff d (directionPoly q c e)≠0) : totalDegree6 d=sixDegree q := by
  by_contra hn
  apply hd
  rw [directionPoly_coeff,if_neg hn]

end FQHEResearch.JainSixDirectionPolynomials
