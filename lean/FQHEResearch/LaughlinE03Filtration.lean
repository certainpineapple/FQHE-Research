import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import FQHEResearch.LaughlinE03Colon

/-! The degree filtration of (45). Words of length k include shorter
monomials by padding with zₛ = 1, and can use no unused variables. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open LinearMap Module

def word (s k : ℕ) (u : Fin k → Fin (s+1)) := ∏ i, z s (u i)

def fil (s k : ℕ) := Submodule.span ℂ (Set.range (word s k))

instance fil_finite (s k : ℕ) : Module.Finite ℂ (fil s k) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

def proj (s m k : ℕ) : fil s k →ₗ[ℂ] P ⧸ I s m :=
  (Ideal.Quotient.mkₐ ℂ (I s m)).toLinearMap.comp (fil s k).subtype

def H (s m k : ℕ) := finrank ℂ (range (proj s m k))

theorem proj_zero {s m k : ℕ} (x : fil s k) :
    proj s m k x = 0 ↔ x.val ∈ I s m := Ideal.Quotient.eq_zero_iff_mem

theorem z_top (s : ℕ) : z s s = 1 := by
  induction s <;> simp_all

theorem fil_one (s k : ℕ) : 1 ∈ fil s k := by
  apply Submodule.subset_span
  exact ⟨fun _ => Fin.last s, by simp [word, z_top]⟩

theorem fil_step (s k : ℕ) : fil s k ≤ fil (s+1) k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  apply Submodule.subset_span
  exact ⟨fun i => (u i).succ, by simp [word]⟩

theorem fil_mul {s k : ℕ} {x : P} (hx : x ∈ fil s k) :
    x * z s 0 ∈ fil s (k+1) := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨u,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨Fin.cons 0 u, ?_⟩
    simp [word, Fin.prod_univ_succ, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

theorem kill_fil {s k : ℕ} {f : P} (hf : f ∈ fil s k) : kill s f = f := by
  induction hf using Submodule.span_induction with
  | mem y h =>
    obtain ⟨u,rfl⟩ := h
    simp only [word, map_prod, kill_fix le_rfl]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

theorem H_pos {s m : ℕ} (hm : m ≤ 2*s) (k : ℕ) : 1 ≤ H s m k := by
  have h : (1 : P) ∉ I s m := by
    induction s generalizing m with
    | zero =>
      have : m = 0 := by omega
      simp [this, I]
    | succ s ih =>
      intro h
      apply ih (m := m-2) (by omega)
      simpa using kill_mem (s := s) (m := m) (Submodule.mem_sup_left h)
  apply finrank_pos_iff.mpr
  let x : fil s k := ⟨1, fil_one s k⟩
  refine ⟨⟨(proj s m k).rangeRestrict x, 0, fun he => h ((proj_zero x).mp ?_)⟩⟩
  exact congrArg Subtype.val he

end FQHEResearch.LaughlinE03