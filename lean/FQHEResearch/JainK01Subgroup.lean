import FQHEResearch.JainK01Invariant
import FQHEResearch.JainK01Local

/-! Paper II, Appendix A3. A spectator tuple in any subcluster
can be extracted in stages, in arbitrary orders of the two frames. -/

namespace FQHEResearch.JainK01Subgroup
open FQHEResearch
open JainK01Tensor JainK01Restriction JainK01Rows JainK01Grade JainK01Allowed
open JainK01Local JainK01Slices JainK01Invariant
open JainA02FluxBasis JainA02PhysicalHilbert JainA06 JainA09Tensor

variable {N k l M p : ℕ} {J K : Type} [Fintype J] [Fintype K]
  (e : Index N ≃ Index k ⊕ J) (E : Index N ≃ Index l ⊕ K)

theorem full_extract (hp : 1 ≤ p) (v : J → ℕ) {f : Coeffs N} (hf : f ∈ full N p) :
    extract e v f ∈ full k p := by
  have h : full N p ≤ (full k p).comap (extract e v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact symm_restrict e hp _ (fun i => ordinary_mem (a i)) v
  exact h hf

theorem lifted_coordinates (f : FluxSpace N M) :
    physicalEquiv _ _ f ∈ lifted e M p ↔
      ∀ v, extract e v (coordinates N f.val) ∈ full k p := by
  rw [lifted_mem]
  simp_rw [sliceH_apply,localSpace_mem,coordinates_slice]
  refine ⟨fun h v => ?_,fun h v => h _⟩
  by_cases hv : ∀ j, v j < M+1
  · exact h (fun j => ⟨v j,hv j⟩)
  obtain ⟨j,hj⟩ := not_forall.mp hv
  have hz : extract e v (coordinates N f.val) = 0 := by
    funext x
    change coordinates N f.val (join e x v) = 0
    apply coordinates_high _ _ (outside e j)
    simp [join,outside]
    omega
  rw [hz]
  exact Submodule.zero_mem _

omit [Fintype J] [Fintype K] in
theorem inner_embedding (h : cluster e ⊆ cluster E) :
    ∃ a : Index k ↪ Index l, ∀ i, inside E (a i) = inside e i := by
  have hi (i) : ∃ j, inside E j = inside e i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem (inside e)
      (Finset.mem_univ i)))
    exact ⟨j,hj⟩
  choose a ha using hi
  exact ⟨⟨a,fun i j hij => (inside e).injective
    ((ha i).symm.trans ((congrArg (inside E) hij).trans (ha j)))⟩,ha⟩

omit [Fintype J] [Fintype K] in
theorem nested_extract {I : Type} (d : Index l ≃ Index k ⊕ I)
    (hd : ∀ i, inside E (inside d i) = inside e i)
    (v : J → ℕ) (f : Coeffs N) :
    ∃ (w : K → ℕ) (u : I → ℕ), extract e v f = extract d u (extract E w f) := by
  let g := join e (fun _ => 0) v
  refine ⟨g ∘ outside E,g ∘ inside E ∘ outside d,?_⟩
  funext x
  change f (join e x v) = f (join E (join d x (g ∘ inside E ∘ outside d)) (g ∘ outside E))
  apply congrArg f
  have h (y : Index N) (hy : ∀ i, y ≠ inside e i) : join e x v y = g y := by
    cases he : e y with
    | inl i => exact (hy i (by simp [inside,← he])).elim
    | inr j => simp [g,join,he]
  funext y
  obtain ⟨y,rfl⟩ := E.symm.surjective y
  cases y with
  | inr j =>
    rw [h _ (by intro i; rw [← hd]; simp [inside])]
    simp [join,outside]
  | inl j =>
    obtain ⟨j,rfl⟩ := d.symm.surjective j
    cases j with
    | inl i =>
      have he : E.symm (.inl (d.symm (.inl i))) = e.symm (.inl i) := hd i
      simp only [join,E.apply_symm_apply,d.apply_symm_apply,Sum.elim_inl]
      rw [he,e.apply_symm_apply]; rfl
    | inr j =>
      rw [h _ (by intro i; rw [← hd]; simp [inside])]
      simp [join,inside,outside]

theorem lifted_le (hp : 1 ≤ p) (h : cluster e ⊆ cluster E) :
    lifted E M p ≤ lifted e M p := by
  classical
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
  obtain ⟨a,ha⟩ := inner_embedding e E h
  let d := (Equiv.sumCompl (fun j => j ∈ Set.range a)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective a a.injective).symm (Equiv.refl _))
  rw [lifted_coordinates] at hx ⊢
  intro v
  obtain ⟨w,u,hu⟩ := nested_extract e E d ha v (coordinates N f.val)
  rw [hu]
  exact full_extract d hp u (hx w)

end FQHEResearch.JainK01Subgroup
