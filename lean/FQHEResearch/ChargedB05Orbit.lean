import FQHEResearch.ChargedB05Multiplet

namespace FQHEResearch.Exciton
open JainA02PhysicalHilbert JainA02FluxOperators JainA02LadderAlgebra
open JainA02RelativeIdeal JainA02FluxBasis JainA05LocalRows
open SingleQP hiding Row

variable {p m q J K : ℕ} {x y : H q (p*q+m)} {f f' : P q}
  {g : ℕ → ℝ} {g₆ : ℝ}

/-- Lower the actual coherent polynomials, before extracting definite
spin. No projection onto an angular sector occurs in this definition. -/
noncomputable def orbit (p m J K : ℕ) (f f' : P q) : PairIndex J K → P q :=
  Sum.elim (fun i=>descent (lowerLinear (p*q+m) Finset.univ) i.val f)
    (fun j=>descent (lowerLinear (p*q+m) Finset.univ) j.val f')

theorem lower_mod (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : f - polynomial q (p*q+m) x ∈ ordinary p m q) (i : ℕ) :
    descent (lowerLinear (p*q+m) Finset.univ) i f -
      polynomial q (p*q+m) (descent (down q (p*q+m)) i x) ∈ ordinary p m q := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [descent,descent,polynomial_down,←map_sub,←electron_down]
    rw [←electron_down] at ih
    exact ordinary_axis hp hm .down ih

theorem orbit_mod (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : Multiplet p m J g g₆ f x) (h' : Multiplet p m K g g₆ f' y) (i : PairIndex J K) :
    orbit p m J K f f' i - polynomial q (p*q+m) (family p m J K x y i) ∈ ordinary p m q := by
  cases i with
  | inl i => exact lower_mod hp hm h.representative i.val
  | inr i => exact lower_mod hp hm h'.representative i.val

theorem orbit_independent (hp : 1 ≤ p) (hm : m+4 ≤ q+1)
    (h : Multiplet p m J g g₆ f x) (h' : Multiplet p m K g g₆ f' y) (hne : J ≠ K) :
    LinearIndependent ℂ ((ordinary p m q).mkQ ∘ orbit p m J K f f') := by
  let L := (ordinary p m q).mkQ.comp (polynomial q (p*q+m))
  have he : (ordinary p m q).mkQ ∘ orbit p m J K f f' = L ∘ family p m J K x y := by
    funext i
    apply sub_eq_zero.mp
    simp only [Function.comp_apply,L,LinearMap.comp_apply,←map_sub]
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact orbit_mod hp hm h h' i
  rw [he]
  apply (family_independent h.peak h'.peak hne).map
  have hs : Submodule.span ℂ (Set.range (family p m J K x y)) ≤ (sector p m q)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact family_extra hp hm h.peak h'.peak i
  rw [show LinearMap.ker L = sector p m q by
    unfold L sector
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]]
  exact disjoint_iff_inf_le.mpr fun v hv=>sector_zero v hv.2 (hs hv.1)

theorem orbit_zero (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hn : 6 < q+1)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆)
    (h : Multiplet p m J g g₆ f x) (h' : Multiplet p m K g g₆ f' y) (i : PairIndex J K) :
    ∃ v : H q (p*q+m), polynomial q (p*q+m) v = orbit p m J K f f' i ∧
      ZeroMode p g g₆ v := by
  have hr := orbit_mod hp hm h h' i
  let w := physicalEquiv _ _ ⟨_,ordinary_flux hp hm hr⟩
  have hw : polynomial _ _ w =
      orbit p m J K f f' i - polynomial q (p*q+m) (family p m J K x y i) := polynomial_eq _
  have hs : w ∈ sector p m q := by rw [sector,Submodule.mem_comap,hw]; exact hr
  refine ⟨w + family p m J K x y i,by rw [map_add,hw,sub_add_cancel],?_⟩
  exact admitted_zero hp hn hg hg₆ _ (Submodule.add_mem _ (sector_in_admitted hp hm hs)
    (family_admitted h.peak h'.peak i))

end FQHEResearch.Exciton
