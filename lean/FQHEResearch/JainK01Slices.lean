import FQHEResearch.JainK01Local

/-! Paper II, Appendix A1. The physical extraction of any labelled
spectator monomial agrees with extraction before imposing the cap. -/

open MvPolynomial
namespace FQHEResearch.JainK01Slices
open FQHEResearch
open JainK01Tensor JainK01Allowed JainK01Restriction JainK01Local JainK01Projection
open JainA02FluxBasis JainA02PhysicalAdjoint JainA06

variable {N n k M p : ℕ} {J : Type} [Fintype J]
  (e : Index N ≃ Index k ⊕ J) (v : J → Fin (M+1))

theorem coordinates_high (f : FluxSpace N M) (x : Exp N)
    (i : Index N) (hi : M < x i) : coordinates N f.val x = 0 := by
  by_contra hn
  have h := monomial_le_degreeOf i (mem_support_iff.mpr (show coeff (exponent x) f.val ≠ 0 from hn))
  exact not_le_of_gt hi (h.trans (f.prop i))

theorem coordinates_slice (f : FluxSpace N M) :
    coordinates k (slice e v f).val = extract e (fun j => (v j).val) (coordinates N f.val) := by
  funext x
  change _ = coordinates N f.val (join e x (fun j => (v j).val))
  by_cases h : ∀ i, x i < M+1
  · let a : Config k M := fun i => ⟨x i,h i⟩
    have he : join e x (fun j => (v j).val) = fun i => (mergeCfg e a v i).val := by
      funext i
      cases hi : e i <;> simp [join,mergeCfg,hi,a]
    rw [he]
    exact slice_coeff e v f a
  · obtain ⟨i,hi⟩ := not_forall.mp h
    rw [coordinates_high _ _ i (by omega)]
    symm
    apply coordinates_high _ _ (inside e i)
    simp [join,inside]
    omega

theorem wave_local (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (v : J → Fin (flux n p+1)) :
    coordinates k (slice e v (wave s p)).val ∈ full k p := by
  rw [coordinates_slice]
  exact wave_restrict e s hn hp _

theorem wave_slice (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (v : J → Fin (flux n p+1)) (t : ℕ) :
    JainA09Slice.slice Finset.univ t (slice e v (wave s p)).val ∈ D k p t :=
  slice_mem t (wave_local e s hn hp v)

end FQHEResearch.JainK01Slices
