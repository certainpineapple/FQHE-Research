import FQHEResearch.JainK01Combined

/-! Appendix C. At the zero-weight pole the accepted subspace is
exactly the tested invariant space. In particular there is no hidden
higher relative sector at the nine-particle boundary. -/

namespace FQHEResearch.JainK01Center
open FQHEResearch
open JainK01Tensor JainK01Parent JainK01Descent JainK01Invariant JainK01Crossing
open JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen JainA02LadderAlgebra
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02UnitaryHighestSpan
open JainA06 JainA09Ladder JainA09Pole JainA09Rule JainA09Invariant JainA09Tensor

variable {N M p t : ℕ} {S : Finset (Index N)}

theorem above (h : S.card*M < 2*t) : highRelativeSpan (M:=M) S t = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨f,m,r,hm,hr,hz,rfl⟩
  have he : f = 0 := by
    by_contra hn
    obtain ⟨l,hl,_⟩ := ladder_length hn hr hz
    omega
  have hd : descent (lowerFlux S) r f = 0 := by
    rw [he]
    induction r with
    | zero => rfl
    | succ r ih => rw [descent,ih,map_zero]
  rw [hd,map_zero]
  exact Submodule.zero_mem _

theorem center {W : Submodule ℂ (H N M)} (hW : Invariant S W)
    (ht : 2*t = S.card*M) (o : Index N) (ho : o ∈ S) : accepted S t W = W := by
  rw [accepted_eq hW ht.le o ho,above (by omega),bot_sup_eq]

theorem one_slice (hp : 1 ≤ p) (ht : 2*t = (N+1)*M) {x : H N M}
    (h : B N p t x = 0) (hs : (Finset.univ : Finset (Index N)).card = N+1)
    (v : {i : Index N // i ∉ (Finset.univ : Finset (Index N))} → Fin (M+1)) :
    sliceH (frame Finset.univ hs) v x ∈ localSpace N M p := by
  have he := (B_zero _ _ _ _).mp h Finset.univ
  let e := frame Finset.univ hs
  have hg : cluster e = Finset.univ := frame_set _ _
  have hc : 2*t = (cluster e).card*M := by rw [hg,hs,ht]
  rw [term,dif_pos hs,averaged_iff,center (lifted_invariant e hp) hc 0
    (by rw [hg]; simp)] at he
  exact (lifted_mem e _).mp he v

theorem invariant_line {f : FluxSpace N M} (hR : raiseFlux S f = 0)
    (hL : lowerFlux S f = 0) (hZ : zFlux S f = 0) :
    Invariant S (ℂ ∙ physicalEquiv N M f) := by
  have hs (A : FluxSpace N M →ₗ[ℂ] FluxSpace N M) (ha : A f = 0) :
      Stable (transport A) (ℂ ∙ physicalEquiv N M f) := by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,transport_apply,ha,(physicalEquiv N M).map_zero,smul_zero]
    exact Submodule.zero_mem _
  exact ⟨hs _ hR,hs _ hL,hs _ hZ⟩

end FQHEResearch.JainK01Center
