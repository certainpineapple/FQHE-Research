import FQHEResearch.JainSixInternalReindex

open Matrix Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainSixCommonSums
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixCanonicalFrame
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixVandermondeFamily
open FQHEResearch.JainSixBlockDependence
open FQHEResearch.JainSixCoefficientFactor
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixCommonRows
open FQHEResearch.JainSixInternalReindex

def insidePermEquiv {n : ℕ} (hn : 3≤n) :
    Equiv.Perm (Block n true) ≃ Equiv.Perm (Fin 6) where
  toFun p := (insideFrame hn).trans (p.trans (insideFrame hn).symm)
  invFun p := (insideFrame hn).symm.trans (p.trans (insideFrame hn))
  left_inv p := by apply Equiv.ext; intro i; simp
  right_inv p := by apply Equiv.ext; intro i; simp

theorem insidePerm_sign {n : ℕ} (hn : 3≤n) (p : Equiv.Perm (Block n true)) :
    sign (insidePermEquiv hn p)=sign p := by
  unfold insidePermEquiv
  change sign ((insideFrame hn).trans (p.trans (insideFrame hn).symm))=_
  rw [← Equiv.trans_assoc]
  change sign ((((insideFrame hn).symm).symm.trans p).trans (insideFrame hn).symm)=_
  rw [sign_symm_trans_trans]

def insideFamilyEquiv {n q : ℕ} (hn : 3≤n) :
    (Fin q→Equiv.Perm (Block n true)) ≃ (Fin q→Equiv.Perm (Fin 6)) where
  toFun a f := insidePermEquiv hn (a f)
  invFun p f := (insidePermEquiv hn).symm (p f)
  left_inv a := by funext f; exact (insidePermEquiv hn).symm_apply_apply (a f)
  right_inv p := by funext f; exact (insidePermEquiv hn).apply_symm_apply (p f)

/-- Same actual internal exponent sum in the common Fin6 frame. -/
def localExponent {q : ℕ} (p : Fin q→Equiv.Perm (Fin 6)) (i : Fin 6) : ℕ :=
  ∑ f,(p f i).val

theorem insideInput_common {n q : ℕ} (hn : 3≤n) (a : Fin q→Equiv.Perm (Block n true)) :
    insideInput hn a=localExponent (insideFamilyEquiv hn a) := rfl

/-- Two fixed native six-variable coefficient functions. They
depend only on q and the six output exponents, NOT n, M, or
any spectator particle or canonical frame. -/
noncomputable def commonLocalSum (q : ℕ) (m : Fin 6→ℕ) (c e : ℝ) : ℝ :=
  ∑ p : Fin q→Equiv.Perm (Fin 6),
    (∏ f,((sign (p f):ℤ):ℝ))*(commonSix (localExponent p) m c e).det

theorem common_sum_reindex {n q : ℕ} (hn : 3≤n) (m : Fin 6→ℕ) (c e : ℝ) :
    (∑ a : Fin q→Equiv.Perm (Block n true),
      (∏ f,((sign (a f):ℤ):ℝ))*(commonSix (insideInput hn a) m c e).det)=
      commonLocalSum q m c e := by
  classical
  unfold commonLocalSum
  rw [← (insideFamilyEquiv hn).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [insideInput_common hn a]
  have hs : (∏ f,((sign (a f):ℤ):ℝ))=
      ∏ f,((sign (insideFamilyEquiv hn a f):ℤ):ℝ) := by
    apply Finset.prod_congr rfl
    intro f _
    change ((sign (a f):ℤ):ℝ)=((sign (insidePermEquiv hn (a f)):ℤ):ℝ)
    rw [insidePerm_sign]
  rw [hs]

set_option maxRecDepth 4096 in
/-- Sum of the actual internal Slater determinant over ALL
internal native Vandermonde permutations has the two fixed
common six functions, with only scalar M-dependent factors. -/
theorem internal_sum_two_directions {n q : ℕ} (hn : 4≤n) (upper : Bool)
    (hS : AlignExists n (selectedSet upper)) (M : ℝ) (m : Part n→ℕ) :
    ((sign ((explicitColEquiv (by omega : 3≤n) (selectedSet upper) hS).trans
       (explicitRowEquiv hn upper).symm):ℤ):ℝ)*
      (∑ a : Fin q→Equiv.Perm (Block n true),insideFunction (selectedSet upper) M m a)=
      (M+2)^2 * ((if upper then M-1 else 3)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 1 0+
        (if upper then -1 else 1)*commonLocalSum q (insideOutput (by omega : 3≤n) m) 0 1) := by
  classical
  rw [Finset.mul_sum]
  unfold insideFunction
  let h3 : 3≤n := by omega
  let s : ℝ := ((sign ((explicitColEquiv h3 (selectedSet upper) hS).trans
    (explicitRowEquiv hn upper).symm):ℤ):ℝ)
  let c : ℝ := if upper then M-1 else 3
  let e : ℝ := if upper then -1 else 1
  let F (a : Fin q→Equiv.Perm (Block n true)) : ℝ := ∏ f,((sign (a f):ℤ):ℝ)
  let A (a : Fin q→Equiv.Perm (Block n true)) : ℝ :=
    (commonSix (insideInput h3 a) (insideOutput h3 m) 1 0).det
  let B (a : Fin q→Equiv.Perm (Block n true)) : ℝ :=
    (commonSix (insideInput h3 a) (insideOutput h3 m) 0 1).det
  calc
    _ = ∑ a : Fin q→Equiv.Perm (Block n true),(M+2)^2*(c*(F a*A a)+e*(F a*B a)) := by
      apply Finset.sum_congr rfl
      intro a _
      change s*(F a*blockDet (selectedSet upper) true M (assembleFamily a (fun _=>Equiv.refl _)) m)=_
      calc
        _ = F a*(s*blockDet (selectedSet upper) true M (assembleFamily a (fun _=>Equiv.refl _)) m) := by ring
        _ = F a*((M+2)^2*(c*A a+e*B a)) := by unfold s c A B e; rw [internal_block_two_directions]
        _ = _ := by ring
    _ = (M+2)^2*(c*(∑ a,F a*A a)+e*(∑ a,F a*B a)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    _ = _ := by
      unfold F A B
      rw [common_sum_reindex h3 (insideOutput h3 m) 1 0,common_sum_reindex h3 (insideOutput h3 m) 0 1]

end FQHEResearch.JainSixCommonSums
