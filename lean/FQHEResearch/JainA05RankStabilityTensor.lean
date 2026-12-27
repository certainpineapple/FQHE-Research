import FQHEResearch.JainA05RankStabilityRows
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Paper I, §11. The projected exterior tensor and its row span.
The empty partition contributes the first term. The remaining list
of partitions can be arbitrary, so no enumeration is trusted here. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

def zMu (u : List ℕ+) : ℕ :=
  ∏ j ∈ u.toFinset, j.val ^ u.count j * (u.count j).factorial

theorem zMu_pos (u : List ℕ+) : 0 < zMu u :=
  Finset.prod_pos fun j _ => Nat.mul_pos (pow_pos j.2 _) (Nat.factorial_pos _)

variable {n D : ℕ} {M E : Type*} [Fintype M] [AddCommGroup E] [Module ℂ E]

/-- P s is the degree-t internal projection of the row wedge s,
extended by zero off the desired degree and cardinality. Columns
of this tensor correspond to complementary exterior row sets. -/
noncomputable def rowTensor (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (s : Finset (Fin (2*n))) : E :=
  orientation sᶜ • P sᶜ +
    ∑ m, ((-(p : ℂ))^(parts m).length / (zMu (parts m) : ℂ)) •
      ∑ b, word (down n p) (parts m) s b •
        (orientation bᶜ • ∑ a, word (up n) (parts m) a bᶜ • P a)

theorem map_rowTensor (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (f : E →ₗ[ℂ] ℂ) :
    f ∘ rowTensor p parts P = complement (f ∘ P) +
      ∑ m, ((-(p : ℂ))^(parts m).length / (zMu (parts m) : ℂ)) •
        (word (down n p) (parts m) *ᵥ
          complement ((word (up n) (parts m))ᵀ *ᵥ (f ∘ P))) := by
  funext s
  simp only [Function.comp_apply, rowTensor, map_add, map_sum, map_smul, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, complement, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  have hd : instDecidableEqFin (2*n) = (fun a b => LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  simp only [hd]

theorem rowTensor_mem (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (s : Finset (Fin (2*n))) :
    rowTensor p parts P s ∈ Submodule.span ℂ (Set.range P) := by
  let U := Submodule.span ℂ (Set.range P)
  have hp (a) : P a ∈ U := Submodule.subset_span ⟨a, rfl⟩
  refine U.add_mem (U.smul_mem _ (hp _)) ?_
  refine U.sum_mem fun m _ => U.smul_mem _ ?_
  refine U.sum_mem fun b _ => U.smul_mem _ (U.smul_mem _ ?_)
  exact U.sum_mem fun a _ => U.smul_mem _ (hp a)

/-- Exact span equality after performing the exterior projection.
No injectivity of the internal projected rows is assumed. -/
theorem rowTensor_span (p : ℕ) (hn : D < n) (parts : M → List ℕ+)
    (P : Finset (Fin (2*n)) → E) (hp : ∀ a, P a ≠ 0 → weight rowWeight a ≤ D) :
    Submodule.span ℂ (Set.range (rowTensor p parts P)) =
      Submodule.span ℂ (Set.range P) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact rowTensor_mem p parts P s
  · let U := Submodule.span ℂ (Set.range (rowTensor p parts P))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U (P s)).mp
    intro f hf
    have he : f ∘ rowTensor p parts P = 0 := by
      funext a
      exact (U.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [map_rowTensor] at he
    have hv : ∀ a, (f ∘ P) a ≠ 0 → weight rowWeight a ≤ D := by
      intro a ha
      exact hp a fun hz => ha (by rw [Function.comp_apply, hz, map_zero])
    have hzero := closed_shell_vanishes p hn parts (fun m => zMu (parts m)) (f ∘ P) hv he
    exact congrFun hzero s

/-- At fixed s,t, D=t+s-p·choose(s,2). This includes the case where
the signed D would be negative and the grade equation forces P=0. -/
theorem projected_span (p s t : ℕ)
    (hn : (p+1)*s + (t+s-p*s.choose 2+1) + 2 ≤ n)
    (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (hgrade : ∀ a, P a ≠ 0 → weight rowWeight a + p*s.choose 2 = t+s) :
    Submodule.span ℂ (Set.range (rowTensor p parts P)) =
      Submodule.span ℂ (Set.range P) := by
  apply rowTensor_span p (D := t+s-p*s.choose 2) (by omega)
  intro a ha
  have hg := hgrade a ha
  omega

end FQHEResearch.JainA05RankStability.Exterior
