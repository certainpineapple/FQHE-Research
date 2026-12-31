import FQHEResearch.ChargedF06Order
import FQHEResearch.ChargedF06Window
import FQHEResearch.JainA05Eigenspace

/-! Paper IV, IV.2. Projected support in all orbitals at the original
flux. A homogeneous polynomial outside the row image with all one-slot
slices in the row image supplies the obstruction in the finite window. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02FluxBasis JainA02OriginalEq13
open JainA05RankStability.Exterior JainA05LocalRows JainA05CoefficientDegree
open JainA05Eigenspace JainA01OriginalHamiltonian JainA08Occupation
open ParticleSupport JainA05NestedAction

variable {k u r p t : ℕ}

noncomputable def projected (e : Split (N k) u r) (p : ℕ) :=
  support e (Submodule.span ℂ {physicalNative k p})

theorem projected_ne (e : Split (N k) u r) (hp : 1 ≤ p) : projected e p ≠ ⊥ := by
  apply support_ne_bot
  rw [Ne,Submodule.span_singleton_eq_bot]
  intro h
  apply target_ne k p hp
  have hz : (⟨physicalNative k p,native_mem k p hp⟩ : Z k p) = 0 := Subtype.ext h
  rw [target,hz,map_zero]

theorem projected_le (e : Split (N k) u r) (hp : 1 ≤ p) :
    projected e p ≤ U r p ⊓ FluxSpace r (flux k p) := by
  refine (support_line_le e _ _).mpr fun d => ⟨physicalNative_coefficient e d hp,?_⟩
  exact coefficient_flux e d (ZtoFlux k p ⟨_,native_mem k p hp⟩)

theorem projected_physical (e : Split (N k) u r) (hp : 1 ≤ p) :
    ∀ f ∈ projected e p, f ∈ FluxSpace r (flux k p) ∧ Statistics p f := by
  intro f hf
  have h := projected_le e hp hf
  exact ⟨h.2,JainA05Alternant.U_statistics hp h.1⟩

theorem projected_upper (e : Split (N k) u r) (p : ℕ) :
    r+1 ∈ orders p (flux k p) (projected e p) := order_upper _ _ _

theorem projected_minimum (e : Split (N k) u (r+1)) (hp : 1 ≤ p)
    (hn : (p+1)*(r+1)+3 ≤ k+3)
    (hd : t+(r+1)-p*(r+1).choose 2+(r+1)+3 ≤ k+3)
    {F : P (r+1)} (hm : F ∈ FluxSpace (r+1) (flux k p)) (hf : Statistics p F)
    (ht : IsHomogeneous F t) (hout : F ∉ U (r+1) p)
    (hs : ∀ g : Split (r+1) 0 r, ∀ d, coefficient g d F ∈ U r p) :
    IsLeast (orders p (flux k p) (projected e p)) (r+2) := by
  refine minimum_of_last (projected_ne e hp) (projected_physical e hp) hm hf
    (fun h => hout (projected_le e hp h).1) ?_
  intro g d
  rw [projected,← support_combine]
  have hle := (coefficient_homogeneous g d ht).totalDegree_le
  exact low_mem (combine e g) hp hn (hs g d) (by omega)

end FQHEResearch.OrderJump
