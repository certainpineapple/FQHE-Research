import FQHEResearch.JainJK04SignedWitness

open scoped BigOperators
namespace FQHEResearch.JainJK04SignedRank
open MvPolynomial
open JainA06 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA01HighestProjection JainA01LocalRieszDirection
open JainJK04SignedTotal JainJK04SignedWitness JainA02OriginalEq13

/-- Physical exchange sector in the actual flux space, without
imposing any lower-body restriction. -/
noncomputable def statFlux (n p M : ℕ) : Submodule ℂ (FluxSpace n M) where
  carrier:={f | Statistics p f.val}
  zero_mem':=fun _=>by simp
  add_mem':=by
    intro f g hf hg σ
    change rename σ (f.val+g.val)=_*(f.val+g.val)
    rw [map_add,hf σ,hg σ,mul_add]
  smul_mem':=by
    intro a f hf σ
    change rename σ (a•f.val)=_*(a•f.val)
    rw [map_smul,hf σ,mul_smul_comm]

noncomputable def physicalPeak (p n M d : ℕ) : Submodule ℂ (H n M) :=
  peakSpace Finset.univ d ⊓ (statFlux n p M).comap (physicalEquiv n M).symm.toLinearMap

theorem physicalPeak_mem {p n M d : ℕ} (f : FluxSpace n M) :
    physicalEquiv n M f∈physicalPeak p n M d ↔
      physicalEquiv n M f∈peakSpace Finset.univ d ∧ Statistics p f.val := by
  change _∈_ ⊓ _ ↔ _
  rw [Submodule.mem_inf]
  change (_∈_ ∧ (physicalEquiv n M).symm (physicalEquiv n M f)∈statFlux n p M) ↔ _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Rank of the net operator restricted to the physical highest
weight block. For a rotational scalar these are exactly its
multiplicity-block ranks; the magnetic components are not counted
again. This definition makes sense even for more general maps. -/
noncomputable def blockRank {M : ℕ} (p : ℕ) (A : LocalFamily M) (n d : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.range ((A n).comp (physicalPeak p n M d).subtype))

theorem active_rank_pos {M p n d : ℕ} {A : LocalFamily M} (h : ActivePeak p A n d) :
    0<blockRank p A n d := by
  obtain ⟨f,hs,hm,hn⟩:=h
  let L := (A n).comp (physicalPeak p n M d).subtype
  have hy : A n (physicalEquiv n M f)∈LinearMap.range L :=
    ⟨⟨physicalEquiv n M f,(physicalPeak_mem f).mpr ⟨hm,hs⟩⟩,rfl⟩
  by_contra h0
  have he : Module.finrank ℂ (LinearMap.range L)=0:=by
    change ¬0<Module.finrank ℂ (LinearMap.range L) at h0
    omega
  have hz : LinearMap.range L=⊥:=Submodule.finrank_eq_zero.mp he
  rw [hz,Submodule.mem_bot] at hy
  exact hn hy

/-- Distinct required multiplicity blocks. Indices are particle
count minus one, precisely as in the physical operator family. -/
def requiredBlock (p : ℕ) : Index p→ℕ×ℕ :=
  Sum.elim (fun i=>(1,pairDeficit p i))
    (fun j=>(j.val+2,if j.val=3 then sixCut p else deficit p (j.val+2)))

theorem requiredBlock_injective (p : ℕ) : Function.Injective (requiredBlock p) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (pair_injective p (congrArg Prod.snd h))
  · have he:=congrArg Prod.fst h
    change 1=j.val+2 at he
    omega
  · have he:=congrArg Prod.fst h
    change i.val+2=1 at he
    omega
  · have he:=congrArg Prod.fst h
    change i.val+2=j.val+2 at he
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem requiredBlock_active (p : ℕ) (hp : 0<p) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (A : LocalFamily (flux 0 p)) (h : SignedMatches p (t:ℂ) A) (i : Index p) :
    ActivePeak p A (requiredBlock p i).1 (requiredBlock p i).2 := by
  have hM : 5*p+1≤flux 0 p:=by unfold flux; omega
  rcases i with i|i
  · exact signed_pair_forced h hM i
  · fin_cases i
    · exact signed_column_forced h hp hM (n:=2) (by decide) (by decide)
    · exact signed_column_forced h hp hM (n:=3) (by decide) (by decide)
    · exact signed_column_forced h hp hM (n:=4) (by decide) (by decide)
    · exact signed_six_forced hp t ht hu A h

/-- The common finite list at this one actual flux alone forces
the full uniform signed lower bound. The set of blocks may
include redundant/zero entries and arbitrarily many bodies.
The covering condition just says the list includes every
nonzero block of its net rotational scalar. -/
theorem signed_rank_lower (r : ℕ) (hr : 0<r) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (A : LocalFamily (flux 0 (2*r))) (h : SignedMatches (2*r) (t:ℂ) A)
    (L : Finset (ℕ×ℕ))
    (hcover : ∀ n d, (n,d)∉L→blockRank (2*r) A n d=0) :
    r+3≤∑ a∈L,blockRank (2*r) A a.1 a.2 := by
  classical
  let e:=requiredBlock (2*r)
  have hpos (i : Index (2*r)) : 0<blockRank (2*r) A (e i).1 (e i).2 :=
    active_rank_pos (requiredBlock_active (2*r) (by omega) t ht hu A h i)
  have hsub : Finset.univ.image e⊆L := by
    intro a ha
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ha
    by_contra hn
    exact (Nat.ne_of_gt (hpos i)) (hcover _ _ hn)
  calc
    r+3=Fintype.card (Index (2*r)):=(JainJK04Reduced.reducedAt_count r hr).symm
    _=∑ _ : Index (2*r),(1:ℕ):=by simp
    _≤∑ i : Index (2*r),blockRank (2*r) A (e i).1 (e i).2 :=
      Finset.sum_le_sum (fun i _=>hpos i)
    _=∑ a∈Finset.univ.image e,blockRank (2*r) A a.1 a.2:=by
      rw [Finset.sum_image (requiredBlock_injective (2*r)).injOn]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Nat.zero_le _)

end FQHEResearch.JainJK04SignedRank
