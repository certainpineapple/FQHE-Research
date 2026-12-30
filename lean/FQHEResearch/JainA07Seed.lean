import FQHEResearch.JainA07Exchange

/-! The exchange projection of the three raw coefficient rows
has the correct weight already. Applying the extremal series to this
vector imposes the remaining highest-weight condition. -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA02PhysicalHilbert JainA02FluxEigen
open JainA02FluxOperators JainA02HighestWeightDegree JainA02RelativeIdeal

variable {M p : ℕ}

theorem zed_coeff (x : H 5 M) (d : Label 5) :
    coeff d (polynomial (zed x)).val =
    weightAt (N:=5) M Finset.univ (∑ i, d i) * coeff d (polynomial x).val := by
  obtain ⟨f,rfl⟩ := (physicalEquiv 5 M).surjective x
  rw [zed,transport_apply,polynomial,polynomial,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  change coeff d (clusterTwiceZ M Finset.univ f.val) = _
  rw [clusterTwiceZ,coeff_sub,coeff_C_mul,coeff_C_mul,vector_euler_coeff,
    weightAt,sub_mul,mul_assoc]
  rfl

theorem ell_zed (hp : 1 ≤ p) (x : H 5 M) :
    ellLocal p M (zed x) = weightAt (N:=5) M Finset.univ (sixCut p) * ellLocal p M x := by
  rw [ellLocal,ellLocal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change ellWeight p z * coeff _ (polynomial (zed x)).val = _
  rw [zed_coeff,label16_degree _ hp,mul_left_comm]
  rfl

noncomputable def seed (p M : ℕ) : H 5 M :=
  (exchangeSpace p M).orthogonalProjection (rawLocalRiesz p M)

theorem seed_mem (p M : ℕ) : seed p M ∈ exchangeSpace p M :=
  ((exchangeSpace p M).orthogonalProjection (rawLocalRiesz p M)).prop

theorem seed_inner {x : H 5 M} (hx : x ∈ exchangeSpace p M) :
    @inner ℂ _ _ (seed p M) x = ellLocal p M x := by
  have he : rawLocalRiesz p M - seed p M ∈ (exchangeSpace p M)ᗮ :=
    (exchangeSpace p M).sub_orthogonalProjection_mem_orthogonal _
  have h := (Submodule.mem_orthogonal' _ _).mp he x hx
  rw [inner_sub_left,rawLocalRiesz_inner,sub_eq_zero] at h
  exact h.symm

theorem seed_eigen (hp : 1 ≤ p) (M : ℕ) :
    zed (seed p M) = weightAt (N:=5) M Finset.univ (sixCut p) • seed p M := by
  let a := weightAt (N:=5) M Finset.univ (sixCut p)
  have h (x : H 5 M) (hx : x ∈ exchangeSpace p M) :
      @inner ℂ _ _ (zed (seed p M) - a • seed p M) x = 0 := by
    have ha : starRingEnd ℂ a = a := by simp [a,weightAt,map_ofNat]
    rw [inner_sub_left,inner_smul_left,ha,seed_inner hx,zed,← transport_z_adjoint]
    change @inner ℂ _ _ (seed p M) (zed x) - _ = _
    rw [seed_inner (zed_exchange hx),ell_zed hp]
    exact sub_self _
  apply sub_eq_zero.mp
  exact inner_self_eq_zero.mp (h _ ((exchangeSpace p M).sub_mem
    (zed_exchange (seed_mem _ _)) ((exchangeSpace p M).smul_mem _ (seed_mem _ _))))

end FQHEResearch.JainA07