import FQHEResearch.StaticD02Missing
import FQHEResearch.StaticD02Rank

/-! Both one-hole branches survive and together exhaust the actual static kernel. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open Module

def holeBasis (p : ℕ) (h : q+2 = 2*m+4) : Level m → lowest p (q+1) (p*q+m) :=
  projected p m q ∘ wedgeBasis h

theorem holeBasis_apply (p : ℕ) (h : q+2 = 2*m+4) (k : Level m) :
    holeBasis p h k = projected p m q (slater (occupied h k)) :=
  congrArg (projected p m q) (wedgeBasis_apply h k)

theorem hole_independent (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (h : q+2 = 2*m+4) :
    LinearIndependent ℂ (holeBasis p h) :=
  (wedgeBasis h).linearIndependent.map' (projected p m q)
    (ker_eq_bot.mpr (projected_injective p m q hp hm))

theorem hole_span (hp : 1 ≤ p) (h : q+2 = 2*m+4) :
    Submodule.span ℂ (Set.range (holeBasis p h)) = ker (S p (q+1) (p*q+m)) :=
  (image_span (wedgeBasis h) (projected p m q)).trans (projected_kernel p m q hp).symm

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The two specified hole spans form an internal direct sum in K. -/
def HoleBranches (b : Level m → V) (K : Submodule ℂ V) (n : ℕ) : Prop :=
  Disjoint (lowerHoles b) (upperHoles b) ∧
    lowerHoles b ⊔ upperHoles b = K ∧
    finrank ℂ (lowerHoles b) = n ∧ finrank ℂ (upperHoles b) = n+2

theorem hole_decomposition (b : Level m → V) (K : Submodule ℂ V)
    (hi : LinearIndependent ℂ b) (hk : Submodule.span ℂ (Set.range b) = K) (hn : m+1 = n) :
    HoleBranches b K n := by
  obtain ⟨hd,hs⟩ := hole_split b hi
  obtain ⟨hl,hu⟩ := hole_ranks b hi
  exact ⟨hd,hs.trans hk,hl.trans hn,hu.trans (by omega)⟩

end

/-- At N=2n+1 and m=n−1 the lower and upper holes give complementary
subspaces of the zero modes, of dimensions n and n+2. -/
theorem hole_branches (p n : ℕ) (hp : 1 ≤ p) (hn : 2 ≤ n) :
    HoleBranches (holeBasis p (m := n-1) (q := 2*n) (by omega))
      (ker (S p (2*n+1) (p*(2*n)+(n-1)))) n := by
  have he : 2*n+2 = 2*(n-1)+4 := by omega
  exact hole_decomposition _ _ (hole_independent (m := n-1) (q := 2*n) hp (by omega) he)
    (hole_span hp he) (by omega)

end
end FQHEResearch.StaticD02
