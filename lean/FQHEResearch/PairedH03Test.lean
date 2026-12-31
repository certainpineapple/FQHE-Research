import FQHEResearch.PairedH03ColorSlots
import FQHEResearch.PairedH03Fit

/-! A line specialization of the actual physical polynomial. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

variable {n : ℕ} {K L : Finset (Fin n)}
  {v : Fin (N+1) → Fin n × Bool} {z : Fin n → ℂ}

def testEval (z : Fin n → ℂ) (v : Fin (N+1) → Fin n × Bool) : P N →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (shift z ∘ v)

theorem test_term (t : ℂ) (e : Coloring N a b) (Q : Poly (PairVar a b)) :
    testEval z v (regularTerm t e Q) = atSlots t z (v ∘ e.symm) Q := by
  rw [regularTerm,map_mul,directed,paint_map,atSlots]
  have he : testEval z v ∘ tagVars e = shift z ∘ v ∘ e.symm := by
    funext i
    simp [testEval,tagVars]
  rw [he,testEval,eval₂Hom_C,eval₂Hom_rename,Function.comp_assoc]

theorem test_fit (H : Scene v K L) (hb : b ≤ K.card+L.card)
    (e : Coloring N a b) (Q : Poly (PairVar a b))
    (hn : ¬ Polynomial.X^(2*L.card+1) ∣ testEval z v (regularTerm t e Q)) :
    K.card+L.card = b ∧ Fits (v ∘ e.symm) (blueSet a b) K L := by
  rw [test_term,atSlots] at hn
  have hh := fit_of_leading (z:=z) (h:=Polynomial.C (t/2-1)) (B:=blueSet a b)
    (H.relabel e.symm) (fun hp => hn (dvd_mul_of_dvd_left hp _)) (by simpa using hb)
  simpa using hh

theorem test_lower (H : Scene v K L) (hb : b < K.card+L.card)
    (Q : Poly (PairVar a b)) (t : ℂ) (z : Fin n → ℂ) :
    Polynomial.X^(2*L.card+1) ∣ testEval z v (ordinary N t Q) := by
  rw [ordinary,map_sum]
  apply Finset.dvd_sum
  intro e _
  by_contra hn
  exact hb.ne (test_fit H hb.le e Q hn).1.symm

end FQHEResearch.PairedH03
