import FQHEResearch.PairedH03Readout
import FQHEResearch.PairedH03Sector
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! On the maximal-pair chart the image contains a fixed nonzero multiple
of every symmetric remainder. Multiplicities need only be nonzero. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

variable {N a c s n j : ℕ}

def Contains (V : Submodule ℂ (P N)) (a c n : ℕ) :=
  ∀ q ∈ pairSpace a c n, average N q ∈ V

def restrictTo (e : Coloring N a c) (E : Fin c ≃ PairVar a s) (V : Submodule ℂ (P N)) :=
  (rename (R:=ℂ) (merge e E)).toLinearMap.comp V.subtype

theorem readout_mem (e : Coloring N a c) (E : Fin c ≃ PairVar a s)
    (V : Submodule ℂ (P N)) (h : Contains V a c n) {p : Poly (PairVar a s)}
    (hp : p ∈ pairSpace a s n) :
    rename (merge e E) (core e) * p ∈ LinearMap.range (restrictTo e E V) := by
  obtain ⟨q,hq,hp'⟩ := graded_lift E hp
  obtain ⟨k,hk,he⟩ := average_readout e E (q:=q) hq.2
  rw [hp',← Nat.cast_smul_eq_nsmul ℂ] at he
  have hh : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  exact (Submodule.smul_mem_iff _ hh).mp ⟨⟨average N q,h q hq⟩,he⟩

theorem rank_readout (e : Coloring N a c) (E : Fin c ≃ PairVar a s)
    (V : Submodule ℂ (P N)) [Module.Finite ℂ V] (h : Contains V a c n) :
    Module.finrank ℂ (pairSpace a s n) ≤ Module.finrank ℂ (LinearMap.range (restrictTo e E V)) := by
  letI : NoZeroDivisors (Poly (PairVar a s)) := JainA02GroupingShiftBridge.rpoly_noZeroDivisors a s
  let Q := pairSpace a s n
  let W := LinearMap.range (restrictTo e E V)
  let z := rename (merge e E) (core e)
  let L : Q →ₗ[ℂ] W :=
    { toFun := fun x => ⟨z*x.val, readout_mem e E V h x.prop⟩
      map_add' := fun x y => Subtype.ext (mul_add z x.val y.val)
      map_smul' := fun r x => Subtype.ext (mul_smul_comm r z x.val) }
  have hi : Function.Injective L := by
    intro x y he
    have he' : z*x.val = z*y.val := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel₀ (core_own e E) he')
  exact LinearMap.finrank_le_finrank_of_injective hi

def realizes (V : Submodule ℂ (P N)) (j : ℕ) (d : ℤ) :=
  Contains V (smallGroup (N+1) d) (largeGroup (N+1) d) (j-neutral d)

theorem paired_sum (S : Finset ℤ) (V : Submodule ℂ (P N)) [Module.Finite ℂ V]
    (h : ∀ d ∈ S, Allowed (N+1) j d ∧ realizes V j d) :
    ∑ d ∈ S, sector d j ≤ Module.finrank ℂ V := by
  induction S using Finset.induction_on_max generalizing V with
  | h0 => simp
  | step d S hlt ih =>
    obtain ⟨hd,hv⟩ := h d (mem_insert_self _ _)
    let e : Coloring N (smallGroup (N+1) d) (largeGroup (N+1) d) :=
      Fintype.equivOfCardEq (by simp [PairVar, hd.size])
    let E : Fin (largeGroup (N+1) d) ≃ PairVar (smallGroup (N+1) d) (freeSites (N+1) d) :=
      Fintype.equivOfCardEq (by simp [PairVar, hd.rest])
    let L := restrictTo e E V
    let U := (LinearMap.ker L).map V.subtype
    have hlow : ∀ i ∈ S, Allowed (N+1) j i ∧ realizes U j i := by
      intro i hi
      obtain ⟨ha,hb⟩ := h i (mem_insert_of_mem hi)
      refine ⟨ha,fun q hq => ⟨⟨_,hb q hq⟩,?_,rfl⟩⟩
      exact average_zero e E (ha.lt hd (hlt _ hi)) q
    have hU := ih U hlow
    unfold U at hU
    rw [Submodule.finrank_map_subtype_eq] at hU
    rw [sum_insert (fun h' => (hlt d h').false),← L.finrank_range_add_finrank_ker,
      ← hd.dimension]
    exact Nat.add_le_add (rank_readout e E V hv) hU

end FQHEResearch.PairedH03
