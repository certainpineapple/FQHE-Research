import FQHEResearch.ChargedF05Outside

/-! Put two successive exterior exponent lists side by side. The
intermediate sector may itself have no inside particles. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05Detector
open JainA05CoefficientDegree JainA05ProbeSpan JainA02OriginalEq13 JainA01OriginalHamiltonian

variable {n r q m u p k ℓ t : ℕ}

def stack (e : Split n u r) (g : Layout (r+1) m q) : Layout (n+1) m (u+1+q) :=
  e.trans ((Equiv.sumCongr (Equiv.refl _) g).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

def append (a : Exp u) (d : Fin q → ℕ) : Fin (u+1+q) → ℕ :=
  Sum.elim a d ∘ (@finSumFinEquiv (u+1) q).symm

theorem column_stack (e : Split n u r) (g : Layout (r+1) m q)
    (a : Exp u) (d : Fin q → ℕ) (F : P n) :
    column ℓ (stack e g) (append a d) F = column ℓ g d (coefficient e a F) := by
  funext x
  let D := join (stack e g) (append a d) x
  have ho : restrictExp (outIdx e) D = a := by
    ext i
    change Sum.elim (append a d) (fun j => (x j).val) (stack e g (e.symm (.inl i))) = _
    simp [stack,append]
  have hi : restrictExp (inIdx e) D = join g d x := by
    ext i
    change Sum.elim (append a d) (fun j => (x j).val) (stack e g (e.symm (.inr i))) =
      Sum.elim d (fun j => (x j).val) (g i)
    cases he : g i <;> simp [stack,append,he]
  rw [column_apply,coeff_separate e,ho,hi]
  rfl

theorem stack_mem (e : Split n u r) (g : Layout (r+1) m q)
    (a : Exp u) (d : Fin q → ℕ) (F : P n) (ha : ∀ i, ℓ ≤ a i) (hd : ∀ i, ℓ ≤ d i) :
    column ℓ g d (coefficient e a F) ∈ hard ℓ F m := by
  rw [← column_stack e]
  apply hard_mem
  intro i
  unfold append
  rw [Function.comp_apply]
  cases (@finSumFinEquiv (u+1) q).symm i with
  | inl i => exact ha i
  | inr i => exact hd i

theorem high_to_schmidt (hp : 1 ≤ p) (e : Split (N k) u r)
    (g : Layout (r+1) m q) (ht : t + ℓ ≤ base p (r+2))
    (hn : (p+1)*(r+1)+(t+(r+1)-p*(r+1).choose 2+1)+2 ≤ k+3)
    (F : P r) (hF : F ∈ JainA05LocalRows.U r p) (hg : IsHomogeneous F t)
    (d : Fin q → ℕ) (hd : ∀ i, ℓ ≤ d i) : column ℓ g d F ∈ schmidt k p ℓ m := by
  suffices Ugrade r p t ≤ (schmidt k p ℓ m).comap (column ℓ g d) from this ⟨hF,hg⟩
  rw [← physicalNative_slice e hp t hn]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  by_cases hz : slice t (separate e (physicalNative k p)) a = 0
  · rw [hz]; exact Submodule.zero_mem _
  have ha := outside_high hp e (physicalNative_U k p) a ht hz
  change column ℓ g d (homogeneousComponent t (coefficient e a (physicalNative k p))) ∈ schmidt k p ℓ m
  rw [homogeneousComponent_of_mem (coefficient_homogeneous e a (native_grade k p))]
  split
  · exact stack_mem e g a d _ ha hd
  · rw [map_zero]; exact Submodule.zero_mem _

end FQHEResearch.OrbitalWindow
