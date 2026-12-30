import FQHEResearch.JainA09Allowed
import FQHEResearch.JainA09Hamiltonian

/-! Paper I, §27, Eqs. (rot:closed) and (rot:flux). On the
physical statistics sector the two Hamiltonians have equal kernels.
The parameter N in H N M counts particles minus one. -/

namespace FQHEResearch.JainA09Sphere
open FQHEResearch
open JainA02PhysicalHilbert JainA02OriginalEq13 JainA02FluxBasis JainA02FourBoundary
open JainA01OriginalHamiltonian JainA01OriginalBoundary JainA08Occupation
open JainA09Hamiltonian JainA09Rows JainA09Allowed JainA09First
open JainA09Comparison JainA09Budget JainA09Boundary

variable {a n k p M h : ℕ}

/-- Six-particle test at 15p+3, summed over every six-subset. -/
noncomputable def B6 (p : ℕ) : H a M →ₗ[ℂ] H a M := six p (L6 p)

/-- Four-particle test at 6p on the entire four-particle system. -/
noncomputable def B4 (p : ℕ) : H 3 M →ₗ[ℂ] H 3 M := four p (L4 p)

theorem B6_zero (hp : 1 ≤ p) (f : FluxSpace a M) (hs : Statistics p f.val) :
    B6 p (physicalEquiv _ _ f) = 0 ↔ Passes p (physicalEquiv _ _ f) := by
  rw [B6,six_allowed hp,six_iff f hs]

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem extra (hp : 1 ≤ p) (hn : 4+5*h ≤ n)
    (ha : a+1 = 2*n) (hm : M = p*a+n-2+h)
    (f : FluxSpace a M) (hs : Statistics p f.val) :
    B6 p (physicalEquiv _ _ f) = 0 ↔ originalH p g g6 (physicalEquiv _ _ f) = 0 := by
  have hflux : M+p+2 = 2*n*p+n+h := by
    rw [← ha,add_mul,one_mul,mul_comm a p]
    omega
  have s : Shell a M n p h := ⟨ha,hflux,hp,hn⟩
  exact (B6_zero hp f hs).trans (extra_flux g g6 hg hg6 s hs)

set_option maxRecDepth 5000 in
theorem closed_six (hp : 1 ≤ p) (f : FluxSpace (N k) (flux k p))
    (hs : Statistics p f.val) :
    B6 p (physicalEquiv _ _ f) = 0 ↔ originalH p g g6 (physicalEquiv _ _ f) = 0 := by
  cases k with
  | zero =>
    rw [B6_zero hp f hs]
    exact three_closed (p:=p) (M:=flux 0 p) g g6 hg hg6 hp (by unfold flux; norm_num; omega) f hs
  | succ j =>
    apply extra (h:=0) (n:=j+1+3) g g6 hg hg6 hp (by omega) (count_eq _) _ f hs
    have he : N (j+1) = 2*(j+1+3)-1 := by unfold N; omega
    rw [he,flux]
    rfl

omit hg6 in
theorem closed_four (hp : 1 ≤ p) (f : FluxSpace 3 (p*3)) (hs : Statistics p f.val) :
    B4 p (physicalEquiv _ _ f) = 0 ↔ originalH p g g6 (physicalEquiv _ _ f) = 0 := by
  rw [B4,four_allowed hp,four_iff f hs,four_closed g hg hp f hs]
  exact (original_Eq31_four p hp g g6 hg f hs).symm

omit hg hg6 in
theorem six_line (hp : 1 ≤ p) (f : FluxSpace (N k) (flux k p)) (hs : Statistics p f.val) :
    B6 p (physicalEquiv _ _ f) = 0 ↔ ∃ c : ℂ, f.val = c • physicalNative k p := by
  have hw : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos
  rw [closed_six _ _ hw one_pos hp f hs,original_Eq31 k p hp _ _ hw one_pos f hs]

omit hg hg6 in
theorem four_line (hp : 1 ≤ p) (f : FluxSpace 3 (p*3)) (hs : Statistics p f.val) :
    B4 p (physicalEquiv _ _ f) = 0 ↔ ∃ c : ℂ, f.val = c • nativeFour p := by
  rw [B4,four_allowed hp,four_iff f hs]
  exact four_closed (fun _ => 1) (fun _ _ _ => one_pos) hp f hs

end FQHEResearch.JainA09Sphere
