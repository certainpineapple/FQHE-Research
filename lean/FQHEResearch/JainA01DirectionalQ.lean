import FQHEResearch.JainA01LocalRieszDirection
import FQHEResearch.JainA01SpectatorRaising

open scoped BigOperators
namespace FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorAdjoint
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalH0

variable {N M : ℕ} {J : Type*} [Fintype J]

attribute [local instance] Classical.typeDecidableEq

/-- The genuine local forbidden direction's entire SU2 descending
multiplet tensor the whole spectator Hilbert basis. -/
noncomputable def forbiddenSpan (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) : Submodule ℂ (H N M) :=
  Submodule.span ℂ {x|∃ (v : J→Fin (M+1)) (r : ℕ),
    x=spectatorLiftH e v (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))}

/-- Original physical Q_I, not a square of a coefficient functional.
Every descendant of the actual local highest-and-statistics Riesz
vector with every spectator basis tuple enters the orthogonal
projection on the genuine spherical Hilbert space. -/
noncomputable def directionalQ (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) : H N M→ₗ[ℂ]H N M :=
  (forbiddenSpan e p M).subtype.comp (forbiddenSpan e p M).orthogonalProjection.toLinearMap

theorem directionalQ_zero_iff (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) (x : H N M) :
    directionalQ e p M x=0 ↔
      ∀ (v : J→Fin (M+1)) (r : ℕ),
      @inner ℂ _ _ (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))
        (spectatorExtractH e v x)=0 := by
  have hzero : directionalQ e p M x=0 ↔ x∈(forbiddenSpan e p M)ᗮ := by
    change ((forbiddenSpan e p M).orthogonalProjection x:H N M)=
      ((0:forbiddenSpan e p M):H N M) ↔ _
    rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]
  rw [hzero]
  constructor
  · intro hx v r
    have hm : spectatorLiftH e v (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))∈
      forbiddenSpan e p M:=Submodule.subset_span ⟨v,r,rfl⟩
    have h:=(Submodule.mem_orthogonal _ _).mp hx _ hm
    rw [spectatorLiftH_inner] at h
    exact (mul_eq_zero.mp h).resolve_left (spectatorWeight_ne v)
  · intro hx
    apply (Submodule.mem_orthogonal _ _).mpr
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy=>
      obtain ⟨v,r,rfl⟩:=hy
      rw [spectatorLiftH_inner,hx v r,mul_zero]
    | zero=>exact inner_zero_left _
    | add y z hy hz hy' hz'=>rw [inner_add_left,hy',hz',add_zero]
    | smul a y hy hy'=>rw [inner_smul_left,hy',mul_zero]

/-- Actual global singlet plus highest local/spectator tests gives
all descendants, using the real local adjoint and exact outside
raising mixing from the previous physical tensor proof. -/
theorem directional_descendants_zero (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ)
    (f : FluxSpace N M) (hR : raiseFlux Finset.univ f=0)
    (h : ∀ v:J→Fin (M+1),@inner ℂ _ _ (localDirection p M)
      (spectatorExtractH e v (physicalEquiv N M f))=0) :
    ∀ (r : ℕ) (v:J→Fin (M+1)),
      @inner ℂ _ _ (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))
        (spectatorExtractH e v (physicalEquiv N M f))=0 := by
  intro r
  induction r with
  | zero=>exact h
  | succ r ih=>
    intro v
    rw [descent,← transport_raise_adjoint,local_raiseH_of_global_singlet e v f hR,inner_neg_right]
    have hz : @inner ℂ _ _
        (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))
        (∑ w:J→Fin (M+1),outerRaiseMatrix v w•
          spectatorExtractH e w (physicalEquiv N M f))=0 := by
      simp only [inner_sum,inner_smul_right,ih,mul_zero,Finset.sum_const_zero]
    rw [hz,neg_zero]

/-- Each slice of a true globally statistics-constrained state
lies in the correct six-body physical exchange sector. -/
theorem extracted_exchange (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ)
    (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):FQHEResearch.JainA02RelativeIdeal.P N)^(p-1))*f.val)
    (v:J→Fin (M+1)) :
    spectatorExtractH e v (physicalEquiv N M f)∈exchangeSpace p M := by
  apply (exchange_mem p M _).mpr
  intro σ
  rw [spectatorExtractH_apply]
  unfold permH
  rw [transport_apply,spectatorExtract_parity e v f hpar σ,map_smul]

/-- Equivalence of the original full multiplet projector
and all literal local Eq22 spectator tests *on actual low-channel
zero singlets* with correct exchange statistics. This is the
physical A01 bridge required before using the abstract Eq30 line. -/
theorem directionalQ_ell_iff (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) (hp : 0<p)
    (f : FluxSpace N M) (hR : raiseFlux Finset.univ f=0)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):FQHEResearch.JainA02RelativeIdeal.P N)^(p-1))*f.val)
    (hhigh : physicalEquiv N M f∈highRelativeSpan (clusterSet e) (sixCut p)) :
    directionalQ e p M (physicalEquiv N M f)=0 ↔
      ∀ v:J→Fin (M+1),ellLocal p M (spectatorExtractH e v (physicalEquiv N M f))=0 := by
  rw [directionalQ_zero_iff]
  have he (v:J→Fin (M+1)) :
      @inner ℂ _ _ (localDirection p M) (spectatorExtractH e v (physicalEquiv N M f))=
      ellLocal p M (spectatorExtractH e v (physicalEquiv N M f)) :=
    localDirection_inner p M hp _ (extracted_exchange e p M f hpar v)
      (spectatorExtract_high e v _ _ hhigh)
  constructor
  · intro hx v
    rw [← he v]
    exact hx v 0
  · intro hx v r
    exact directional_descendants_zero e p M f hR (fun w=> (he w).trans (hx w)) r v

/-- The actual orthogonal directional projector is positive, in
the true full physical norm. This is not a penalty proxy. -/
theorem directionalQ_expectation (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) (x : H N M) :
    (@inner ℂ _ _ x (directionalQ e p M x)).re=‖directionalQ e p M x‖^2 := by
  let K:=forbiddenSpan e p M
  let y:=directionalQ e p M x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have h:=(Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y=0 := by
    have he:=congrArg (starRingEnd ℂ) h
    simpa only [inner_conj_symm,map_zero] using he
  change (@inner ℂ _ _ x y).re=‖y‖^2
  have he : x=(x-y)+y:=by abel
  conv_lhs => rw [he]
  rw [inner_add_left,h',zero_add,inner_self_eq_norm_sq_to_K]
  first
  | exact Complex.ofReal_re (‖y‖ ^ 2)
  | rfl
  | norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

end FQHEResearch.JainA01DirectionalQ
