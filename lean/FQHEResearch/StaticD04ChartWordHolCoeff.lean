import FQHEResearch.StaticD04ChartPairPhysicalWord
import FQHEResearch.StaticD04ChartPairOrd
import FQHEResearch.StaticD03ReverseModes

/-! Factor the literal four physical coefficients into chart side rows.
The spectator polynomial is holomorphic, because its LL bit is already
orthogonal in D05.contact. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane MvPolynomial
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

def spectatorValue (i j : Fin s) (w : Word s) (b : Pattern s)
    (z : Fin s → ℂ) : ℂ :=
  ∏ r∈(Finset.univ.erase i).erase j,
    if b r=(w r).1 then z r^(w r).2 else 0

def localSideAmplitude (u : StaticD03.Chart.Pair) (q : Side) (k h : ℕ)
    (z : ℂ) : ℂ :=
  (scale u q 0 * planeJet (monomial u q) k h : ℝ) *
    z^(exponent (monomial u q) k h 0 0).z *
    star z^(exponent (monomial u q) k h 0 0).bar

def chartWordJet (i j : Fin s) (w : Word s) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) : ℂ :=
  (∑ q : Side, localSideAmplitude (w i,w j) q k h (z i)) *
    spectatorValue i j w b z

theorem pair_word_hol_coeff {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (z : Fin s → ℂ) (k : ℕ) (a c' : Bool) :
    pairOrdJet i j z k
      (match a,c' with
        | false,false => regular i j (guidingWord w) b
        | true,false => leftBar i j (guidingWord w) b
        | false,true => rightBar i j (guidingWord w) b
        | true,true => guidingWord w (StaticD05.setPair i j b true true)) =
      (StaticD03.Chart.c (w i) a * StaticD03.Chart.c (w j) c' *
        signs (top (w i) a) (top (w j) c') k : ℝ) *
      z i^(top (w i) a+top (w j) c'-k) * spectatorValue i j w b z := by
  have hh : pairOrdJet i j z k
      (match a,c' with
      | false,false => regular i j (guidingWord w) b
      | true,false => leftBar i j (guidingWord w) b
      | false,true => rightBar i j (guidingWord w) b
      | true,true => guidingWord w (StaticD05.setPair i j b true true)) =
      pairOrdJet i j z k (mixedWord {i,j} w (StaticD05.setPair i j b a c')) := by
    cases a <;> cases c'
    · exact congrArg (pairOrdJet i j z k) (pair_word_physical hne w b false false)
    · exact congrArg (pairOrdJet i j z k) (pair_word_physical hne w b false true)
    · exact congrArg (pairOrdJet i j z k) (pair_word_physical hne w b true false)
    · exact congrArg (pairOrdJet i j z k) (pair_word_physical hne w b true true)
  rw [hh,pair_word_factor hne w b a c']
  classical
  let T := (Finset.univ.erase i).erase j
  by_cases ht : ∀ r∈T,b r=(w r).1
  · have he : ∏ r∈T,guidingAtom r (w r) (b r)=∏ r∈T,X r^(w r).2 := by
      exact Finset.prod_congr rfl fun r hr=>by simp [guidingAtom,ht r hr]
    have hv : spectatorValue i j w b z=∏ r∈T,z r^(w r).2 := by
      exact Finset.prod_congr rfl fun r hr=>if_pos (ht r hr)
    change pairOrdJet i j z k (atom i (w i) a * atom j (w j) c' *
      (∏ r∈T,guidingAtom r (w r) (b r))) = _
    rw [he,hv]
    simp only [atom,scalar,RingHom.comp_apply,Complex.ofRealHom_eq_coe]
    rw [show (C (StaticD03.Chart.c (w i) a:ℂ) * X i ^ top (w i) a) *
        (C (StaticD03.Chart.c (w j) c':ℂ) * X j ^ top (w j) c') *
          (∏ r∈T,X r^(w r).2) =
        C ((StaticD03.Chart.c (w i) a:ℂ) * (StaticD03.Chart.c (w j) c':ℂ)) *
          ((X i^top (w i) a * X j^top (w j) c')*(∏ r∈T,X r^(w r).2)) by
        rw [map_mul]
        ring]
    rw [pairOrdJet_scale,pair_ord_local hne z _ _ k T (by simp [T]) (by simp [T]) (fun r=>(w r).2)]
    push_cast
    ring
  · push_neg at ht
    obtain ⟨r,hr,hr'⟩ := ht
    have hzero : ∏ r∈T,guidingAtom r (w r) (b r)=0 :=
      Finset.prod_eq_zero hr (by simp [guidingAtom,hr'])
    have hv : spectatorValue i j w b z=0 :=
      Finset.prod_eq_zero hr (if_neg hr')
    change pairOrdJet i j z k (atom i (w i) a * atom j (w j) c' *
      (∏ r∈T,guidingAtom r (w r) (b r))) = _
    rw [hzero,hv]
    simp [pairOrdJet]

end
end FQHEResearch.StaticD05.ChartBinding
