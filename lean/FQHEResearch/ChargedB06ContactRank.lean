import FQHEResearch.ChargedB06Basis
import FQHEResearch.ChargedB06Contact
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact codimension of the six-body test. One or two independent
spectator rows suffice in the nonempty blocks of B06. -/

namespace FQHEResearch.ChargedB06

variable {N f D : ℕ} {p : ℕ}

noncomputable def measure (N f D p : ℕ) (t : Table) :
    highest N f D →ₗ[ℂ] (Fin t.size → ℂ) :=
  LinearMap.pi fun i => (contact p (t.key i)).comp (highest N f D).subtype

theorem measure_ker {t : Table} (ht : t.check (N-6) f (D-18) 0 = true) :
    (LinearMap.ker (measure N f D p t)).map (highest N f D).subtype = sector N f D p := by
  have he := Table.exact_of_check ht
  ext c
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v.property, fun s hs => ?_⟩
    have hh := congrFun (LinearMap.mem_ker.mp hv) ⟨t.pos s, (he.right s hs).1⟩
    change contact p (t.key (t.pos s)) v.val = 0 at hh
    rw [(he.right s hs).2] at hh
    exact hh
  · intro hc
    refine ⟨⟨c,hc.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    funext i
    exact hc.2 _ (he.mem i.val i.isLt)

theorem measured_count {d : Data} (h : d.Verified) {t : Table}
    (ht : t.check (d.N-6) d.f (d.D-18) 0 = true)
    (hs : Function.Surjective (measure d.N d.f d.D p t)) :
    Module.finrank ℂ (sector d.N d.f d.D p) = d.r - t.size := by
  letI : FiniteDimensional ℂ (highest d.N d.f d.D) := by
    rw [← h.range]; infer_instance
  have he := (measure d.N d.f d.D p t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, h.dimension,
    Module.finrank_pi_fintype] at he
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at he
  rw [← measure_ker ht, Submodule.finrank_map_subtype_eq]
  omega

theorem one_surjective {s : ℕ} {x : ℕ → ℂ} (hx : x ∈ highest N f D)
    (hn : contact p s x ≠ 0) :
    Function.Surjective (measure N f D p (single s)) := by
  intro v
  let w : highest N f D := ⟨x, hx⟩
  refine ⟨(v (0 : Fin 1) / contact p s x) • w, ?_⟩
  rw [map_smul]
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  exact div_mul_cancel₀ _ hn

theorem two_surjective {s t : ℕ} {x y : ℕ → ℂ} (hx : x ∈ highest N f D)
    (hy : y ∈ highest N f D) (hs : contact p s x ≠ 0)
    (hz : contact p s y = 0) (ht : contact p t y ≠ 0) :
    Function.Surjective (measure N f D p (pair s t)) := by
  intro v
  let a := v (0 : Fin 2) / contact p s x
  let b := (v (1 : Fin 2) - a * contact p t x) / contact p t y
  refine ⟨a • (⟨x,hx⟩ : highest N f D) + b • (⟨y,hy⟩ : highest N f D), ?_⟩
  rw [map_add, map_smul, map_smul]
  funext i
  have hi : i.val = 0 ∨ i.val = 1 := by have : i.val < 2 := i.isLt; omega
  rcases hi with hi|hi
  · obtain rfl : i = (0 : Fin 2) := Fin.ext hi
    change a * contact p s x + b * contact p s y = v (0 : Fin 2)
    rw [hz, mul_zero, add_zero]
    exact div_mul_cancel₀ _ hs
  · obtain rfl : i = (1 : Fin 2) := Fin.ext hi
    change a * contact p t x + b * contact p t y = v (1 : Fin 2)
    unfold b
    rw [div_mul_cancel₀ _ ht]
    ring

end FQHEResearch.ChargedB06
