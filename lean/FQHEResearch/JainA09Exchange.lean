import FQHEResearch.JainA09Orbit
import FQHEResearch.JainA09Tensor

/-! Paper I, §26. Rotating a proper subset need not preserve
global statistics. It preserves precisely the local statistics
needed after fixing a spectator monomial. -/

namespace FQHEResearch.JainA09Exchange
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA06
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Orbit
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09Tensor
open FQHEResearch.JainA09SixLocal

variable {N M p : ℕ} {J : Type*} [Fintype J]

noncomputable def localSector (e : Fin (N+1) ≃ Fin 6 ⊕ J) (p M : ℕ) : Submodule ℂ (H N M) :=
  ⨅ v, (exchangeSpace p M).comap (sliceH e v)

omit [Fintype J] in
theorem sector_mem (e : Fin (N+1) ≃ Fin 6 ⊕ J) (p : ℕ) (x : H N M) :
    x ∈ localSector e p M ↔ ∀ v, sliceH e v x ∈ exchangeSpace p M := by
  simp only [localSector,Submodule.mem_iInf,Submodule.mem_comap]

theorem sector_invariant (e : Fin (N+1) ≃ Fin 6 ⊕ J) (p M : ℕ) :
    Invariant (cluster e) (localSector e p M) := by
  have hi := exchange_invariant p M
  constructor <;> intro x hx <;> rw [sector_mem] at hx ⊢ <;> intro v
  · rw [extract_R]; exact hi.raise _ (hx v)
  · rw [extract_L]; exact hi.lower _ (hx v)
  · rw [extract_Z]; exact hi.height _ (hx v)

theorem rotated_sector (e : Fin (N+1) ≃ Fin 6 ⊕ J) (S : Finset (Fin (N+1)))
    (he : cluster e = S) (f : FluxSpace N M) (hf : Statistics p f.val)
    (t : ℕ) (g : GroupAt S M) (v : J → Fin (M+1)) :
    sliceH e v (pole S t (act S g (physicalEquiv _ _ f))) ∈ exchangeSpace p M := by
  have hi := sector_invariant e p M
  rw [he] at hi
  have hx : physicalEquiv _ _ f ∈ localSector e p M :=
    (sector_mem e _ _).mpr (fun w => extracted_exchange e p M f hf w)
  have hr := (invariant_iff S _).mp hi g _ hx
  exact (sector_mem e p _).mp (stable_pole hi t _ hr) v

noncomputable def sector (N p M : ℕ) : Submodule ℂ (H N M) :=
  ⨅ σ : Equiv.Perm (Fin (N+1)), LinearMap.ker
    (permH σ - (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • LinearMap.id)

theorem sector_iff (x : H N M) :
    x ∈ sector N p M ↔ ∀ σ : Equiv.Perm (Fin (N+1)),
      permH σ x = (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • x := by
  simp [sector,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero]

theorem sector_stats (f : FluxSpace N M) :
    physicalEquiv _ _ f ∈ sector N p M ↔ Statistics p f.val := by
  rw [sector_iff]
  constructor
  · intro h σ
    have he := h σ
    rw [permH,transport_apply,← map_smul] at he
    rw [← permFlux_val,(physicalEquiv N M).injective he]
    change _ • f.val = _
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_pow,map_intCast]
  · intro h σ
    rw [permH,transport_apply,permFlux_of_parity f h,map_smul]

theorem sector_global (N p M : ℕ) : Invariant Finset.univ (sector N p M) := by
  constructor <;> intro x hx <;> rw [sector_iff] at hx ⊢ <;> intro σ
  · rw [permH_raise,hx,map_smul]
  · rw [permH_lower,hx,map_smul]
  · rw [permH_z,hx,map_smul]

end FQHEResearch.JainA09Exchange
