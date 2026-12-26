import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FQHEResearch.JainA02LadderAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Actual su2 relation package, to be populated by the
earlier verified physical cluster operator equations. -/
structure LieLadder (R L Z : V→ₗ[ℂ]V) : Prop where
  RL : ∀ f,R (L f)-L (R f)=Z f
  ZR : ∀ f,Z (R f)-R (Z f)=(2:ℂ)•R f
  ZL : ∀ f,Z (L f)-L (Z f)=(-2:ℂ)•L f

def descent (L : V→ₗ[ℂ]V) : ℕ→V→V
  | 0,v=>v
  | r+1,v=>L (descent L r v)

/-- All descendants of a highest weight have the exact
twice-Jz arithmetic progression, no representation theorem
or numerical Casimir diagonalization. -/
theorem descend_weight (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (v : V) (ell : ℂ) (hv : Z v=ell•v) (r : ℕ) :
    Z (descent L r v)=(ell-2*(r:ℂ))•descent L r v := by
  induction r with
  | zero=>simpa [descent] using hv
  | succ r ih=>
    rw [descent]
    have he:=h.ZL (descent L r v)
    rw [ih,map_smul] at he
    have hh := eq_add_of_sub_eq he
    rw [hh,← add_smul]
    congr 1
    push_cast
    ring

/-- Exact raising coefficient r(ell−r+1), including r=0
highest weight and all multiplicity directions. -/
theorem descend_raise (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (v : V) (ell : ℂ) (hR : R v=0) (hZ : Z v=ell•v) (r : ℕ) :
    R (descent L (r+1) v)=(((r:ℂ)+1)*(ell-(r:ℂ)))•descent L r v := by
  induction r with
  | zero=>
    have he := h.RL v
    rw [hR,map_zero,sub_zero,hZ] at he
    simpa [descent,one_mul] using he
  | succ r ih=>
    have he := h.RL (descent L (r+1) v)
    rw [ih,map_smul,descend_weight R L Z h v ell hZ (r+1)] at he
    have hh := eq_add_of_sub_eq he
    change R (L (descent L (r+1) v))=_ at hh
    rw [descent,hh]
    change ((ell-2*((r+1:ℕ):ℂ))•descent L (r+1) v+
        (((r:ℂ)+1)*(ell-(r:ℂ)))•descent L (r+1) v)=_
    rw [← add_smul]
    congr 1
    push_cast
    ring

/-- If a nonzero highest-weight vector has first zero
descendant at r+1, the physical highest weight ell is exactly
the integer r. This follows algebraically, no external
representation dimension or norm formula assumed. -/
theorem first_zero_highest_integer (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (v : V) (ell : ℂ) (hR : R v=0) (hZ : Z v=ell•v) (r : ℕ)
    (hn : descent L r v≠0) (hz : descent L (r+1) v=0) : ell=(r:ℂ) := by
  have he := descend_raise R L Z h v ell hR hZ r
  rw [hz,map_zero] at he
  have hh := smul_eq_zero.mp he.symm
  have hscalar := hh.resolve_right hn
  have hr : (r:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero r
  exact sub_eq_zero.mp ((mul_eq_zero.mp hscalar).resolve_left hr)

end FQHEResearch.JainA02LadderAlgebra
