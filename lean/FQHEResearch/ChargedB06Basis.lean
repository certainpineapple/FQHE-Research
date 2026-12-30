import FQHEResearch.ChargedB06Uniqueness

/-! A basis of the B.29 solution space, with explicit coefficient
extraction at the free columns. -/

namespace FQHEResearch.ChargedB06.Data

variable (d : Data)

def freeKey (i : Fin d.r) := d.cols.key (d.m+i.val)
def scale (i : Fin d.r) := digit (d.pos (d.m+i.val)) i.val

noncomputable def expand : (Fin d.r → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x := ∑ j : Fin d.r, x j • d.solution j.val
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, Finset.smul_sum, smul_eq_mul,
    smul_smul, RingHom.id_apply]

theorem expand_apply (x : Fin d.r → ℂ) (k : ℕ) :
    d.expand x k = ∑ j, x j * (d.sample k j.val : ℂ) := by
  simp only [expand, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, solution_eq]

variable {d} (h : d.Verified)
include h

theorem Verified.free_data (i : Fin d.r) :
    d.neg (d.m+i.val) = 0 ∧ d.scale i ≠ 0 ∧
    d.pos (d.m+i.val) = d.scale i * unitWord i.val := by
  have hh := run_at h.free i.isLt
  simp only [Data.free, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    Nat.shiftRight_eq_div_pow, pow_mul] at hh
  have he : d.pos (d.m+i.val) = d.scale i * unitWord i.val := hh.2
  refine ⟨hh.1.1, fun hz => hh.1.2 ?_, he⟩
  rw [he, hz, zero_mul]

theorem Verified.diagonal (i j : Fin d.r) :
    d.solution j.val (d.freeKey i) = if i = j then (d.scale i : ℂ) else 0 := by
  have hi : d.m+i.val < d.cols.size := by rw [h.width]; omega
  have hl (k : ℕ) : d.scale i * digit (unitWord i.val) k < base := by
    rw [digit_unit]
    split
    · rw [mul_one]
      exact Nat.mod_lt _ base_pos
    · rw [mul_zero]; exact base_pos
  have hfree := h.free_data i
  rw [solution, read, freeKey, (Table.exact_of_check h.cols).left _ hi, if_pos hi,
    vector, plus, minus, if_pos hi, if_pos hi, hfree.1, hfree.2.2, digit_scale hl, digit_unit]
  simp [digit, Fin.val_inj]

theorem Verified.extract (x : Fin d.r → ℂ) (i : Fin d.r) :
    d.expand x (d.freeKey i) = x i * (d.scale i : ℂ) := by
  simp [expand, h.diagonal]

theorem Verified.injective : Function.Injective d.expand := by
  intro x y he
  funext i
  have hh := congrFun he (d.freeKey i)
  rw [h.extract, h.extract] at hh
  exact mul_right_cancel₀ (by exact_mod_cast (h.free_data i).2.1) hh

theorem Verified.mem (x : Fin d.r → ℂ) : d.expand x ∈ highest d.N d.f d.D  := by
  change (∑ j : Fin d.r, x j • d.solution j.val) ∈ highest d.N d.f d.D
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h.solution_mem _)

theorem Verified.range : LinearMap.range d.expand = highest d.N d.f d.D := by
  ext c
  constructor
  · rintro ⟨x,rfl⟩
    exact h.mem x
  intro hc
  let x := fun i : Fin d.r => c (d.freeKey i) / (d.scale i : ℂ)
  refine ⟨x, sub_eq_zero.mp (h.unique (Submodule.sub_mem _ (h.mem x) hc) ?_)⟩
  intro i hi
  let j : Fin d.r := ⟨i,hi⟩
  change d.expand x (d.freeKey j) - c (d.freeKey j) = 0
  rw [h.extract, show x j = c (d.freeKey j) / (d.scale j : ℂ) from rfl, div_mul_cancel₀ _ (by
    exact_mod_cast (h.free_data j).2.1), sub_self]

theorem Verified.dimension : Module.finrank ℂ (highest d.N d.f d.D) = d.r := by
  rw [← h.range, ← (LinearEquiv.ofInjective _ h.injective).finrank_eq,
    Module.finrank_pi_fintype]
  simp

end FQHEResearch.ChargedB06.Data
