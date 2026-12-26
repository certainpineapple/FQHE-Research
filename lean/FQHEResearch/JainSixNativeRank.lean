import FQHEResearch.JainSixCommonSums

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixInternalReindex
open FQHEResearch.JainSixCommonSums
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainElectronicSaturation

theorem finSix_sign_square (p : Equiv.Perm (Fin 6)) :
    ((sign p:ℤ):ℝ)*((sign p:ℤ):ℝ)=1 := by
  have h : sign p*sign p=1 := calc
    _ = sign p*sign (p⁻¹) := congrArg (sign p*·) (sign_inv p).symm
    _ = _ := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← Int.cast_mul,← Units.val_mul,h]
  simp

/-- All dependence on spectators and n/M for one boundary
choice. The frame signs are fixed by n and S. -/
noncomputable def spectatorScalar {n : ℕ} (hn : 4≤n) (upper : Bool)
    (q : ℕ) (M : ℝ) (m : Part n→ℕ) : ℝ := by
  classical
  exact if h : AlignExists n (selectedSet upper) then
    ((sign (canonicalBase n (selectedSet upper)):ℤ):ℝ)*
    ((sign ((explicitColEquiv (by omega : 3≤n) (selectedSet upper) h).trans
      (explicitRowEquiv hn upper).symm):ℤ):ℝ)*
    (M+2)^2*(∑ b : Fin q→Equiv.Perm (Block n false),outsideFunction (selectedSet upper) M m b)
  else 0

theorem outsideFunction_local {n q : ℕ} (S : Finset ℕ) (hS : AlignExists n S)
    (M : ℝ) (m m' : Part n→ℕ) (hm : ∀ c,sixCols c=false→m c=m' c)
    (b : Fin q→Equiv.Perm (Block n false)) :
    outsideFunction S M m b=outsideFunction S M m' b := by
  unfold outsideFunction
  congr 1
  apply blockDet_local S hS
  · intro c hc f
    rfl
  · exact hm

theorem spectatorScalar_local {n : ℕ} (hn : 4≤n) (upper : Bool) (q : ℕ) (M : ℝ)
    (m m' : Part n→ℕ) (hm : ∀ c,sixCols c=false→m c=m' c) :
    spectatorScalar hn upper q M m=spectatorScalar hn upper q M m' := by
  classical
  unfold spectatorScalar
  by_cases hS : AlignExists n (selectedSet upper)
  · rw [dif_pos hS,dif_pos hS]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact outsideFunction_local (selectedSet upper) hS M m m' hm b
  · rw [dif_neg hS,dif_neg hS]

/-- Each actual selected row contribution is a spectator-only
scalar times a combination of the same two six-variable functions. -/
theorem separatedContribution_common {n q : ℕ} (hn : 4≤n) (upper : Bool)
    (M : ℝ) (m : Part n→ℕ) :
    separatedContribution (q:=q) (selectedSet upper) M m=
      spectatorScalar hn upper q M m*
        ((if upper then M-1 else 3)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 1 0+
         (if upper then -1 else 1)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 0 1) := by
  classical
  unfold separatedContribution spectatorScalar
  by_cases hS : AlignExists n (selectedSet upper)
  · rw [if_pos hS,dif_pos hS]
    let s : ℝ := ((sign ((explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS).trans
      (explicitRowEquiv hn upper).symm):ℤ):ℝ)
    let A := ∑ a : Fin q→Equiv.Perm (Block n true),insideFunction (selectedSet upper) M m a
    let B := ∑ b : Fin q→Equiv.Perm (Block n false),outsideFunction (selectedSet upper) M m b
    let K := (if upper then M-1 else 3)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 1 0+
         (if upper then -1 else 1)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 0 1
    have hss : s*s=1 := finSix_sign_square _
    have hA := internal_sum_two_directions hn upper hS M m (q:=q)
    change s*A=(M+2)^2*K at hA
    have ha : A=s*((M+2)^2*K) := by rw [← hA,← mul_assoc,hss,one_mul]
    change ((sign (canonicalBase n (selectedSet upper)):ℤ):ℝ)*A*B=
      ((sign (canonicalBase n (selectedSet upper)):ℤ):ℝ)*s*(M+2)^2*B*K
    rw [ha]
    ring
  · rw [if_neg hS,dif_neg hS,zero_mul]

/-- Literal assembly of arbitrary six output exponents and
spectator exponents. Fixed insideFrame matches ordered labels. -/
def combineOutput {n : ℕ} (hn : 3≤n) (mi : Fin 6→ℕ) (mo : Block n false→ℕ)
    (i : Part n) : ℕ :=
  if h : sixCols i=true then mi ((insideFrame hn).symm ⟨i,h⟩)
  else mo ⟨i,by cases hi : sixCols i <;> simp_all⟩

theorem combine_inside {n : ℕ} (hn : 3≤n) (mi : Fin 6→ℕ) (mo : Block n false→ℕ) :
    insideOutput hn (combineOutput hn mi mo)=mi := by
  funext i
  unfold insideOutput combineOutput
  rw [dif_pos (insideFrame hn i).prop]
  change mi ((insideFrame hn).symm (insideFrame hn i))=mi i
  rw [Equiv.symm_apply_apply]

theorem combine_outside {n : ℕ} (hn : 3≤n) (mi mi' : Fin 6→ℕ) (mo : Block n false→ℕ)
    (c : Part n) (hc : sixCols c=false) :
    combineOutput hn mi mo c=combineOutput hn mi' mo c := by
  simp [combineOutput,hc]

/-- Actual native q six-body coefficient space has rank at most
two, with the SAME two functions for every n≥4, every flux M,
and every spectator. For each fixed external exponent vector,
the two scalars apply to ALL six internal exponent vectors at
the minimum 15q+9 shifted degree. This is an actual global
coefficient equality, not a selected R/D-probe comparison. -/
theorem native_six_common_span (n q : ℕ) (hn : 4≤n) (hq : 1≤q) (M : ℝ)
    (mo : Block n false→ℕ) :
    ∃ α β : ℝ,∀ mi : Fin 6→ℕ,
      (∑ c : Fin 3×Bool,combineOutput (by omega : 3≤n) mi mo (prefixEmbed (by omega : 3≤n) c))=15*q+9 →
      MvPolynomial.coeff (exponentVector (combineOutput (by omega : 3≤n) mi mo))
        (shiftedProjectedPolynomial n q M)=
        α*commonLocalSum q mi 1 0+β*commonLocalSum q mi 0 1 := by
  let h3 : 3≤n := by omega
  let m0 := combineOutput h3 (fun _=>0) mo
  let a := spectatorScalar hn false q M m0
  let b := spectatorScalar hn true q M m0
  refine ⟨3*a+(M-1)*b,a-b,?_⟩
  intro mi hdeg
  let m := combineOutput h3 mi mo
  change (∑ c : Fin 3×Bool,m (prefixEmbed h3 c))=15*q+9 at hdeg
  change MvPolynomial.coeff (exponentVector m) (shiftedProjectedPolynomial n q M)=_
  rw [actual_six_coefficient_separation hq h3 M m hdeg]
  change separatedContribution (q:=q) (selectedSet false) M m+
    separatedContribution (q:=q) (selectedSet true) M m=_
  rw [separatedContribution_common hn false M m,separatedContribution_common hn true M m]
  have hm : ∀ c,sixCols c=false→m c=m0 c := by
    intro c hc
    exact combine_outside h3 mi (fun _=>0) mo c hc
  rw [spectatorScalar_local hn false q M m m0 hm,spectatorScalar_local hn true q M m m0 hm]
  have hi : insideOutput h3 m=mi := combine_inside h3 mi mo
  rw [hi]
  change a*(3*commonLocalSum q mi 1 0+1*commonLocalSum q mi 0 1)+
    b*((M-1)*commonLocalSum q mi 1 0+(-1)*commonLocalSum q mi 0 1)=_
  ring

end FQHEResearch.JainSixNativeRank
