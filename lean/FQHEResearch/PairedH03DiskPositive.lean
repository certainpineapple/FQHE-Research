import FQHEResearch.PairedH03OriginalLocal
import FQHEResearch.StaticD04Fischer

/-! A disk angular block with its Bargmann (Fischer) norm.
Independent groups of local tests have orthogonal failure projectors.
The positive sum has exactly the polynomial kernel, not merely a
matching dimension. Grouping the tests does not assert equality of
the nonzero spectrum with a differently weighted projector sum. -/

namespace FQHEResearch.PairedH03.DiskProjectors
open MvPolynomial JainA02RelativeIdeal JainA02PhysicalDelta JainA05LocalKernel
open scoped StaticD04 InnerProductSpace
noncomputable section

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

def passPenalty (K : Submodule ℂ V) : V →ₗ[ℂ] V :=
  Kᗮ.subtype.comp Kᗮ.orthogonalProjection.toLinearMap

theorem passPenalty_zero (K : Submodule ℂ V) (x : V) :
    passPenalty K x = 0 ↔ x ∈ K := by
  change (Kᗮ.orthogonalProjection x : V) = ((0 : Kᗮ) : V) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

theorem passPenalty_expectation (K : Submodule ℂ V) (x : V) :
    (@inner ℂ _ _ x (passPenalty K x)).re = ‖passPenalty K x‖^2 := by
  let L := Kᗮ
  let y := passPenalty K x
  have hy : y ∈ L := (L.orthogonalProjection x).prop
  have hz : x-y ∈ Lᗮ := L.sub_orthogonalProjection_mem_orthogonal x
  have h := (Submodule.mem_orthogonal L (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y = 0 := by
    simpa only [inner_conj_symm,map_zero] using congrArg (starRingEnd ℂ) h
  change (@inner ℂ _ _ x y).re = ‖y‖^2
  conv_lhs => rw [show x = (x-y)+y by abel]
  rw [inner_add_left,h',zero_add,inner_self_eq_norm_sq_to_K]
  first | rfl | norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

variable {I : Type*} [Fintype I]

def projectorSum (K : I → Submodule ℂ V) : V →ₗ[ℂ] V :=
  ∑ i, passPenalty (K i)

theorem projectorSum_expectation (K : I → Submodule ℂ V) (x : V) :
    (@inner ℂ _ _ x (projectorSum K x)).re =
      ∑ i, ‖passPenalty (K i) x‖^2 := by
  simp only [projectorSum,LinearMap.sum_apply,inner_sum,Complex.re_sum,
    passPenalty_expectation]

theorem projectorSum_zero (K : I → Submodule ℂ V) (x : V) :
    projectorSum K x = 0 ↔ ∀ i, x ∈ K i := by
  classical
  constructor
  · intro h i
    have he := projectorSum_expectation K x
    rw [h,inner_zero_right,Complex.zero_re] at he
    have hi := Finset.single_le_sum
      (f:=fun i => ‖passPenalty (K i) x‖^2)
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)
    rw [← he] at hi
    have hz : ‖passPenalty (K i) x‖^2 = 0 := le_antisymm hi (sq_nonneg _)
    exact (passPenalty_zero _ _).mp (norm_eq_zero.mp (pow_eq_zero hz))
  · intro h
    simp only [projectorSum,LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (passPenalty_zero _ _).mpr (h i)
end Generic

-- Each pass group is specified by independent local data, not disk/electron.
def residualPass (N : ℕ) : Submodule ℂ (P N) where
  carrier := {Q | Residual Q}
  zero_mem' := by
    refine ⟨?_,?_,?_,?_⟩
    · intro σ; rw [map_zero]
    all_goals exact fun _ _ _ _ => Ideal.zero_mem _
  add_mem' := by
    intro a b ha hb
    refine ⟨?_,?_,?_,?_⟩
    · intro σ; rw [map_add,ha.sym,hb.sym]
    · exact fun S o h ho => Ideal.add_mem _ (ha.cluster3 S o h ho) (hb.cluster3 S o h ho)
    · exact fun S o h ho => Ideal.add_mem _ (ha.cluster4 S o h ho) (hb.cluster4 S o h ho)
    · exact fun S o h ho => Ideal.add_mem _ (ha.cluster5 S o h ho) (hb.cluster5 S o h ho)
  smul_mem' := by
    intro c a ha
    refine ⟨?_,?_,?_,?_⟩
    · intro σ; rw [map_smul,ha.sym]
    all_goals rw [smul_eq_C_mul]
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (ha.cluster3 S o h ho)
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (ha.cluster4 S o h ho)
    · exact fun S o h ho => Ideal.mul_mem_left _ _ (ha.cluster5 S o h ho)

def sixthPass (N : ℕ) : Submodule ℂ (P N) where
  carrier := {Q | sixth Q}
  zero_mem' := fun _ _ _ _ => Ideal.zero_mem _
  add_mem' := fun ha hb S o h ho => Ideal.add_mem _ (ha S o h ho) (hb S o h ho)
  smul_mem' := by
    intro c a ha S o h ho
    rw [smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ (ha S o h ho)

def contactPass (N : ℕ) (t : ℂ) : Submodule ℂ (P N) where
  carrier := {Q | Contact t Q}
  zero_mem' := contact_zero t
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ ha => ha.smul c

abbrev DiskH (N d : ℕ) := ↥(homogeneousSubmodule (Fin (N+1)) ℂ d)

local instance diskH_finite (N d : ℕ) : FiniteDimensional ℂ (DiskH N d) := by
  let g : Fin (N+1) → P N := X
  have he (q : P N) : aeval g q = q := by
    have h : aeval (R:=ℂ) g = AlgHom.id ℂ (P N) := by ext; simp [g]
    rw [h]; rfl
  have hi : Function.Injective (aeval (R:=ℂ) g) := fun x y h => by rwa [he,he] at h
  exact (coordinate_dimension (w:=fun _ => 1) (fun _ => Nat.zero_lt_one)
    (fun i => isHomogeneous_X ℂ i) hi (homogeneousSubmodule (Fin (N+1)) ℂ d) d
    (fun q => ⟨fun hq => ⟨hq,q,he q⟩,fun h => h.1⟩)).1

def quotientPart (N : ℕ) (t : ℂ) (i : Fin 3) : Submodule ℂ (P N) :=
  if i = 0 then residualPass N else if i = 1 then sixthPass N else contactPass N t

def physicalPass (N p j : ℕ) (t : ℂ) (i : Fin 3) :
    Submodule ℂ (DiskH N (angular (N+1) p j)) :=
  (((homogeneousSubmodule (Fin (N+1)) ℂ (blockDegree (N+1) j)) ⊓ quotientPart N t i).map
    (leftMul (Delta N^(p-1)))).comap
      (homogeneousSubmodule (Fin (N+1)) ℂ (angular (N+1) p j)).subtype

theorem physicalPass_mem {N p j : ℕ} {t : ℂ} {i : Fin 3}
    {x : DiskH N (angular (N+1) p j)} :
    x ∈ physicalPass N p j t i ↔ ∃ Q : P N,
      IsHomogeneous Q (blockDegree (N+1) j) ∧ Q ∈ quotientPart N t i ∧
        x.val = Delta N^(p-1)*Q := by
  change x.val ∈ (((homogeneousSubmodule (Fin (N+1)) ℂ (blockDegree (N+1) j)) ⊓
    quotientPart N t i).map (leftMul (Delta N^(p-1)))) ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨Q,hQ,hx⟩
    exact ⟨Q,hQ.1,hQ.2,hx.symm⟩
  · rintro ⟨Q,hQ,hK,hx⟩
    exact ⟨Q,⟨hQ,hK⟩,hx.symm⟩

theorem pass_all_iff {N p j : ℕ} {t : ℂ} (x : DiskH N (angular (N+1) p j)) :
    (∀ i, x ∈ physicalPass N p j t i) ↔
      x.val ∈ electron N p (blockDegree (N+1) j) t := by
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  have hi : Function.Injective (leftMul (Delta N^(p-1))) :=
    leftMul_inj (pow_ne_zero _ (Delta_ne N))
  constructor
  · intro h
    obtain ⟨Q,hQ,h0,hx⟩ := physicalPass_mem.mp (h 0)
    obtain ⟨R,hR,h1,hy⟩ := physicalPass_mem.mp (h 1)
    obtain ⟨S,hS,h2,hz⟩ := physicalPass_mem.mp (h 2)
    have hR' : R = Q := hi (hy.symm.trans hx)
    have hS' : S = Q := hi (hz.symm.trans hx)
    subst R; subst S
    have hres : Residual Q := by simpa [quotientPart,residualPass] using h0
    have hsix : sixth Q := by simpa [quotientPart,sixthPass] using h1
    have hcon : Contact t Q := by simpa [quotientPart,contactPass] using h2
    exact electron_mem.mpr ⟨Q,⟨hQ,hres,hsix,hcon⟩,hx⟩
  · intro h i
    obtain ⟨Q,hQ,hx⟩ := electron_mem.mp h
    apply physicalPass_mem.mpr
    refine ⟨Q,hQ.1,?_,hx⟩
    fin_cases i
    · simpa [quotientPart,residualPass] using hQ.2.1
    · simpa [quotientPart,sixthPass] using hQ.2.2.1
    · simpa [quotientPart,contactPass] using hQ.2.2.2

def diskHamiltonian (N p j : ℕ) (t : ℂ) :
    DiskH N (angular (N+1) p j) →ₗ[ℂ] DiskH N (angular (N+1) p j) :=
  projectorSum (physicalPass N p j t)

theorem diskHamiltonian_zero {N p j : ℕ} {t : ℂ}
    (x : DiskH N (angular (N+1) p j)) :
    diskHamiltonian N p j t x = 0 ↔
      x.val ∈ electron N p (blockDegree (N+1) j) t :=
  (projectorSum_zero _ _).trans (pass_all_iff x)

theorem diskHamiltonian_finrank (N p j : ℕ) (t : ℂ) :
    Module.finrank ℂ (LinearMap.ker (diskHamiltonian N p j t)) =
      Module.finrank ℂ (electron N p (blockDegree (N+1) j) t) := by
  let K := LinearMap.ker (diskHamiltonian N p j t)
  let U := homogeneousSubmodule (Fin (N+1)) ℂ (angular (N+1) p j)
  have hmap : K.map U.subtype = electron N p (blockDegree (N+1) j) t := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (diskHamiltonian_zero x).mp hx
    · intro hy
      let x : U := ⟨y,(physical_iff.mp hy).1⟩
      exact ⟨x,(diskHamiltonian_zero x).mpr hy,rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ U.subtype_injective K).finrank_eq

theorem diskHamiltonian_count {N p j R : ℕ} {t : ℂ}
    (hp : 2 ≤ p) (he : Even p) (ht : t ≠ 0) (hm : Large (N+1) R) (hj : j ≤ R) :
    Module.finrank ℂ (LinearMap.ker (diskHamiltonian N p j t)) =
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  rw [diskHamiltonian_finrank,electron_exact p hm hj ht]

end
end FQHEResearch.PairedH03.DiskProjectors
