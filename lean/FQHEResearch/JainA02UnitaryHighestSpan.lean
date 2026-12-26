import FQHEResearch.JainA02LadderAlgebra
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open scoped ComplexConjugate
namespace FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02LadderAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def Stable (A : V→ₗ[ℂ]V) (U : Submodule ℂ V) : Prop := ∀ v∈U,A v∈U

def Highest (R Z : V→ₗ[ℂ]V) (v : V) (ell : ℂ) : Prop := R v=0 ∧ Z v=ell•v

/-- Span of actual descendants of every highest vector in U.
There is no assumption of single highest-weight multiplicity. -/
noncomputable def HighestSpan (R L Z : V→ₗ[ℂ]V) (U : Submodule ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {w : V | ∃ v∈U,∃ (ell : ℂ) (r : ℕ),Highest R Z v ell ∧ w=descent L r v}

theorem descent_mem (L : V→ₗ[ℂ]V) (U : Submodule ℂ V) (hL : Stable L U)
    (v : V) (hv : v∈U) (r : ℕ) : descent L r v∈U := by
  induction r with
  | zero=>exact hv
  | succ r ih=>exact hL _ ih

theorem highestSpan_le (R L Z : V→ₗ[ℂ]V) (U : Submodule ℂ V) (hL : Stable L U) :
    HighestSpan R L Z U≤U := by
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨v,hv,ell,r,hV,rfl⟩ := hw
  exact descent_mem L U hL v hv r

theorem highestSpan_contains (R L Z : V→ₗ[ℂ]V) (U : Submodule ℂ V)
    (v : V) (hv : v∈U) (ell : ℂ) (hh : Highest R Z v ell) (r : ℕ) :
    descent L r v∈HighestSpan R L Z U :=
  Submodule.subset_span ⟨v,hv,ell,r,hh,rfl⟩

theorem span_stable (A : V→ₗ[ℂ]V) (S : Set V)
    (h : ∀ v∈S,A v∈Submodule.span ℂ S) : Stable A (Submodule.span ℂ S) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv=>exact h v hv
  | zero=>rw [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw hV hW=>rw [map_add]; exact Submodule.add_mem _ hV hW
  | smul r v hv hV=>rw [map_smul]; exact Submodule.smul_mem _ r hV

theorem highestSpan_stable (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z) (U : Submodule ℂ V) :
    Stable R (HighestSpan R L Z U) ∧ Stable L (HighestSpan R L Z U) ∧
      Stable Z (HighestSpan R L Z U) := by
  classical
  constructor
  · apply span_stable
    intro w hw
    obtain ⟨v,hv,ell,r,hV,rfl⟩ := hw
    cases r with
    | zero=>change R v∈_; rw [hV.1]; exact Submodule.zero_mem _
    | succ r=>rw [descend_raise R L Z h v ell hV.1 hV.2]; exact Submodule.smul_mem _ _ (highestSpan_contains R L Z U v hv ell hV r)
  · constructor
    · apply span_stable
      intro w hw
      obtain ⟨v,hv,ell,r,hV,rfl⟩ := hw
      exact highestSpan_contains R L Z U v hv ell hV (r+1)
    · apply span_stable
      intro w hw
      obtain ⟨v,hv,ell,r,hV,rfl⟩ := hw
      rw [descend_weight R L Z h v ell hV.2 r]
      exact Submodule.smul_mem _ _ (highestSpan_contains R L Z U v hv ell hV r)

/-- Exact orthogonal complement invariance under the actual
adjoint ladder pair and selfadjoint Z. It is enough to use
inner identities, not an abstract representation axiom. -/
theorem orthogonal_stable (R L Z : V→ₗ[ℂ]V) (U : Submodule ℂ V)
    (hR : Stable R U) (hL : Stable L U) (hZ : Stable Z U)
    (hRL : ∀ (v w : V),@inner ℂ V _ v (R w)= @inner ℂ V _ (L v) w)
    (hLR : ∀ (v w : V),@inner ℂ V _ v (L w)= @inner ℂ V _ (R v) w)
    (hZZ : ∀ (v w : V),@inner ℂ V _ v (Z w)= @inner ℂ V _ (Z v) w) :
    Stable R Uᗮ ∧ Stable L Uᗮ ∧ Stable Z Uᗮ := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro v hv
    rw [hRL]
    exact hw (L v) (hL v hv)
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro v hv
    rw [hLR]
    exact hw (R v) (hR v hv)
  · intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro v hv
    rw [hZZ]
    exact hw (Z v) (hZ v hv)

theorem stable_inf (A : V→ₗ[ℂ]V) (U W : Submodule ℂ V)
    (hU : Stable A U) (hW : Stable A W) : Stable A (U⊓W) :=
  fun v hv=>⟨hU v hv.1,hW v hv.2⟩

/-- Existence of a nonzero highest weight follows from actual
Euler eigenvector existence in any Z-invariant subspace and
nilpotence of the bounded LLL raising operator. No assumption
of irreducible decomposition. -/
theorem highest_exists (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (U : Submodule ℂ V) (hR : Stable R U) (hZ : Stable Z U) (hU : U≠⊥)
    (he : ∀ W : Submodule ℂ V,W≠⊥→Stable Z W→∃ v∈W,∃ ell : ℂ,v≠0∧Z v=ell•v)
    (hnil : ∀ v : V,∃ r,descent R r v=0) :
    ∃ v∈U,∃ ell,v≠0∧Highest R Z v ell := by
  classical
  obtain ⟨v,hv,ell,hvn,hZv⟩ := he U hU hZ
  let r:=Nat.find (hnil v)
  have hr : descent R r v=0 := Nat.find_spec (hnil v)
  have hrpos : 0<r := by
    by_contra hn
    have hz : r=0 := by omega
    exact hvn (by simpa only [hz,descent] using hr)
  have hprev : descent R (r-1) v≠0 := by
    intro hz
    have hmin := Nat.find_min' (hnil v) hz
    change r≤r-1 at hmin
    omega
  have hraise : R (descent R (r-1) v)=0 := by
    change descent R ((r-1)+1) v=0
    rw [show r-1+1=r by omega]
    exact hr
  have hz (j : ℕ) : Z (descent R j v)=(ell+2*(j:ℂ))•descent R j v := by
    induction j with
    | zero=>simpa [descent] using hZv
    | succ j ih=>
      rw [descent]
      have he := h.ZR (descent R j v)
      rw [ih,map_smul] at he
      rw [eq_add_of_sub_eq he,← add_smul]
      congr 1
      push_cast
      ring
  exact ⟨descent R (r-1) v,descent_mem R U hR v hv _,_,hprev,hraise,hz _⟩

/-- Finite unitary ladder completeness in EVERY stable
subspace. If the span of highest descendants were proper,
its orthogonal complement inside U would be stable and contain
a nonzero highest weight, a contradiction. This proves the
multiplicity-complete decomposition needed for the physical
relative-order projector criterion. -/
theorem unitary_highest_span_eq (R L Z : V→ₗ[ℂ]V) (h : LieLadder R L Z)
    (U : Submodule ℂ V) (hR : Stable R U) (hL : Stable L U) (hZ : Stable Z U)
    (hRL : ∀ (v w : V),@inner ℂ V _ v (R w)= @inner ℂ V _ (L v) w)
    (hLR : ∀ (v w : V),@inner ℂ V _ v (L w)= @inner ℂ V _ (R v) w)
    (hZZ : ∀ (v w : V),@inner ℂ V _ v (Z w)= @inner ℂ V _ (Z v) w)
    (he : ∀ W : Submodule ℂ V,W≠⊥→Stable Z W→∃ v∈W,∃ ell : ℂ,v≠0∧Z v=ell•v)
    (hnil : ∀ v : V,∃ r,descent R r v=0) :
    HighestSpan R L Z U=U := by
  classical
  let H := HighestSpan R L Z U
  have hHU : H≤U := highestSpan_le R L Z U hL
  obtain ⟨hHR,hHL,hHZ⟩ := highestSpan_stable R L Z h U
  obtain ⟨hoR,hoL,hoZ⟩ := orthogonal_stable R L Z H hHR hHL hHZ hRL hLR hZZ
  let T:=U⊓Hᗮ
  have hTR : Stable R T := stable_inf R U Hᗮ hR hoR
  have hTZ : Stable Z T := stable_inf Z U Hᗮ hZ hoZ
  have hT : T=⊥ := by
    by_contra hn
    obtain ⟨v,hv,ell,hvn,hvHigh⟩ := highest_exists R L Z h T hTR hTZ hn he hnil
    have hUmem : v∈U:=hv.1
    have hH : v∈H:=highestSpan_contains R L Z U v hUmem ell hvHigh 0
    have horth : v∈Hᗮ:=hv.2
    have hh := (Submodule.mem_orthogonal H v).mp horth v hH
    exact hvn (inner_self_eq_zero.mp hh)
  apply le_antisymm hHU
  intro v hv
  letI : CompleteSpace H := FiniteDimensional.complete ℂ H
  obtain ⟨a,ha,b,hb,heq⟩ := Submodule.exists_add_mem_mem_orthogonal H v
  have hbU : b∈U := by
    have hB : b=v-a := by rw [heq]; abel
    rw [hB]
    exact U.sub_mem hv (hHU ha)
  have hbT : b∈T:=⟨hbU,hb⟩
  rw [hT,Submodule.mem_bot] at hbT
  rw [heq,hbT,add_zero]
  exact ha

end FQHEResearch.JainA02UnitaryHighestSpan
