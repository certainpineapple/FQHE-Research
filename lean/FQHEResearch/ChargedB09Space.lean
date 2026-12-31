import FQHEResearch.ChargedB09Obstruction
import FQHEResearch.ChargedB09Visible
import FQHEResearch.ChargedB09Contacts
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

/-! The four singlet readouts as a complex vector space. The single
promotion cutoff can be omitted in the obstruction. -/

namespace FQHEResearch.ChargedB09

noncomputable section

abbrev Three := ℂ × ℂ × ℂ
abbrev Sample := Three × ℂ

def sample (f : Probe → List Term) (x : ℕ → ℂ) : Sample :=
  let y := fun p => pairing (liftRows x) (f p)
  ((y p0,y p1,y p2),y p3)

def missing : Sample →ₗ[ℂ] ℂ where
  toFun x := 555653*x.1.1 + 2038020*x.1.2.1 + 24059*x.1.2.2 + 35035*x.2
  map_add' _ _ := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' _ _ := by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring

theorem missing_sample (f : Probe → List Term) (x : ℕ → ℂ) :
    missing (sample f x) = relation (fun p => pairing (liftRows x) (f p)) := rfl

def inputs (bound : ℕ → Prop) : Set Sample :=
  { y | (∃ x, Supported 2 0 0 x ∧ Highest 0 x ∧ Passes ordinary x ∧ y = sample ordinary x) ∨
    ∃ k x, 2 ≤ k ∧ bound k ∧ SingleWeight k 0 x ∧ Highest k x ∧
      Passes (single k) x ∧ y = sample (single k) x }

def first (bound : ℕ → Prop) := Submodule.span ℂ (inputs bound)

def last := Submodule.span ℂ
  { y | ∃ x, Supported 2 2 0 x ∧ Highest 2 x ∧ Passes double x ∧ y = sample double x }

theorem first_le (b : ℕ → Prop) : first b ≤ LinearMap.ker missing := by
  apply Submodule.span_le.mpr
  rintro _ (⟨x,_,hx,_,rfl⟩ | ⟨k,x,hk,_,hw,hx,_,rfl⟩)
  · change missing (sample ordinary x) = 0
    rw [missing_sample]
    exact ordinary_relation hx
  · change missing (sample (single k) x) = 0
    rw [missing_sample]
    exact single_relation hk hw hx

theorem first_upper (b : ℕ → Prop) : Module.finrank ℂ (first b) ≤ 3 := by
  have h : first b < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm := first_le b
    rw [he] at hm
    have hz : missing ((0,0,0),1) = 0 := hm (Submodule.mem_top)
    norm_num [missing] at hz
  have ht := Submodule.finrank_lt_finrank_of_lt h
  have hd : Module.finrank ℂ Sample = 4 := by simp [Sample,Three,Module.finrank_prod]
  rw [finrank_top, hd] at ht
  exact Nat.le_of_lt_succ ht

end

end FQHEResearch.ChargedB09
