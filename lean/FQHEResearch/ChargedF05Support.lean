import FQHEResearch.ChargedF05Column
import FQHEResearch.ChargedF05Layers
import FQHEResearch.JainA05ProbeSpan

/-! W.2. Schmidt support in labelled coordinates is the span of the
columns with all exterior indices ≥ ℓ. Tuple labellings are immaterial
for a vector of fixed exchange statistics. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA08Occupation

variable {n q m ℓ p k : ℕ}

def hard (ℓ : ℕ) (F : P n) : Sectors ℓ := fun m =>
  Submodule.span ℂ {v | ∃ q, ∃ e : Layout (n+1) m q, ∃ d : Fin q → ℕ,
    (∀ i, ℓ ≤ d i) ∧ v = column ℓ e d F}

def schmidt (k p ℓ : ℕ) := hard ℓ (physicalNative k p)

def disk (p ℓ : ℕ) : Sectors ℓ
  | 0 => ⊤
  | m+1 => (U m p).map (window ℓ)

theorem hard_mem (e : Layout (n+1) m q) (F : P n) (d : Fin q → ℕ)
    (hd : ∀ i, ℓ ≤ d i) : column ℓ e d F ∈ hard ℓ F m :=
  Submodule.subset_span ⟨q,e,d,hd,rfl⟩

theorem relabel_column (e g : Layout (n+1) m q) {F : P n} (hf : Statistics p F)
    (d : Fin q → ℕ) :
    ∃ c : ℂ, column ℓ g d F = c • column ℓ e d F := by
  let σ := g.trans e.symm
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)
  refine ⟨c,?_⟩
  funext x
  have he : Finsupp.mapDomain σ (join g d x) = join e d x := by
    ext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    rw [Finsupp.mapDomain_apply σ.injective]
    change Sum.elim d (fun j => (x j).val) (g i) =
      Sum.elim d (fun j => (x j).val) (e (e.symm (g i)))
    rw [Equiv.apply_symm_apply]
  have hc : (((Equiv.Perm.sign σ : ℤ) : P n)^(p-1)) = C c := by
    simp only [c,map_pow,map_intCast]
  have H := coeff_rename_mapDomain _ σ.injective F (join g d x)
  rw [he,hf,hc,coeff_C_mul] at H
  exact H.symm

theorem hard_eq (e : Layout (n+1) m q) {F : P n} (hf : Statistics p F) :
    hard ℓ F m = Submodule.span ℂ
      {v | ∃ d : Fin q → ℕ, (∀ i, ℓ ≤ d i) ∧ v = column ℓ e d F} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨q',g,d,hd,rfl⟩
    have he : q' = q := by have h1 := layout_size e; have h2 := layout_size g; omega
    subst q'
    obtain ⟨c,hc⟩ := relabel_column (ℓ:=ℓ) e g hf d
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨d,hd,rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨d,hd,rfl⟩
    exact hard_mem e F d hd

theorem schmidt_le (hp : 1 ≤ p) (hm : m < N k+1) :
    schmidt k p ℓ m ≤ disk p ℓ m := by
  cases m with
  | zero => exact le_top
  | succ m =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q,e,d,_,rfl⟩
    cases q with
    | zero => have := layout_size e; omega
    | succ q =>
      let a := Finsupp.equivFunOnFinite.symm d
      exact ⟨_,physicalNative_coefficient e a hp,(column_eq e a _).symm⟩

end FQHEResearch.OrbitalWindow
