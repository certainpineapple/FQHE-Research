import FQHEResearch.JainK02Ordered
import FQHEResearch.JainA10SeparationDescent

/-! The three-level local determinant space as a polynomial subspace.
Arbitrary symmetric multiplication preserves the full unbounded space.
Both angular operators preserve its intersection with the physical cap. -/

open MvPolynomial
namespace FQHEResearch.JainK02Multiplier
open FQHEResearch
open JainK01Tensor JainK01Alternant JainK01Grade JainK01Allowed JainK01Stable
open JainA02RelativeIdeal JainA08Occupation JainA08Orbit JainK02Ordered JainA10Separation

variable {q p : ℕ}

noncomputable def space (q p : ℕ) : Submodule ℂ (P q) :=
  (full q p).comap (coordinates q)

theorem statistics (hp : 1 ≤ p) {f : P q} (hf : f ∈ space q p) : Statistics p f := by
  rw [statistics_coordinates]
  change coordinates q f ∈ full q p at hf
  generalize coordinates q f = u at hf ⊢
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    rw [column,slater_alt hp]
    exact alt_symmetry _ _
  | zero => intro σ x; simp
  | add _ _ _ _ h k => intro σ x; rw [Pi.add_apply,h,k,Pi.add_apply,mul_add]
  | smul _ _ _ h => intro σ x; rw [Pi.smul_apply,h,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem ordered_mul {f : P q} (hf : coordinates q f ∈ ordered q p) (g : P q) :
    coordinates q (f * g) ∈ ordered q p := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [mul_comm,← smul_eq_C_mul,map_smul]; exact Submodule.smul_mem _ _ hf
  | add _ _ h k => rw [mul_add,map_add]; exact Submodule.add_mem _ h k
  | mul_X g i h => rw [← mul_assoc,mul_comm _ (X i),← timesX_coordinates]; exact timesX_mem i h

theorem symmetric_mul (hp : 1 ≤ p) {f : P q} (hf : f ∈ space q p)
    (g : P q) (hg : ∀ σ : Equiv.Perm (Index q), rename σ g = g) : f * g ∈ space q p := by
  have hs : Statistics p (f * g) := by
    rw [statistics_iff]
    intro σ
    rw [map_mul,hg, (statistics_iff _ _).mp (statistics hp hf),smul_mul_assoc]
  have h := alt_mem hp (ordered_mul (full_le _ _ hf) g)
  rw [alt_fixed ((statistics_coordinates p _).mp hs)] at h
  have hc : (Fintype.card (Equiv.Perm (Index q)) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (Submodule.smul_mem_iff _ hc).mp h

theorem multiplier_closed (q e : ℕ) (hp : 1 ≤ p) : ClosedUnderMultiplier (space q p) e :=
  fun _ hf w => symmetric_mul hp hf _ (multiplier_symmetric w e)

theorem invariant (q F : ℕ) (hp : 1 ≤ p) : Invariant F (space q p) :=
  ⟨fun _ hv => raise_poly hp hv,fun _ hv => lower_poly hp F hv⟩

end FQHEResearch.JainK02Multiplier
