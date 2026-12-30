import FQHEResearch.JainA05RankStabilityLocalDet
import FQHEResearch.ChargedC02Readout
import FQHEResearch.ChargedB02CovectorEval

/-! B.51 beyond the B01 injective range. The one-body coordinate
change still exists when the exterior projection may have a kernel. -/

open Polynomial Matrix
namespace FQHEResearch.ChargedC02
open JainA05LocalRows JainA05RankStability.Exterior
noncomputable section

variable {m a q p : ℕ} {P κ c : ℂ}

theorem kappa_ne (p : ℕ) (ha : 0 < a) : chargedPowerKappa p a (a+1) ≠ 0 := by
  have h : chargedPowerKappa p a (a+1) * 2 = ((p+1:ℕ) : ℂ) * (a:ℂ) := by
    unfold chargedPowerKappa chargedPowerC chargedPowerJastrowDegree
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  exact left_ne_zero_of_mul (h.symm ▸
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p) : ((p+1:ℕ) : ℂ) ≠ 0)
      (Nat.cast_ne_zero.mpr ha.ne'))

def rowMap (m : ℕ) (P κ c : ℂ) (he : κ = P-c*((m+2:ℕ):ℂ)) :
    (Label (m+2) → ℂ) →ₗ[ℂ] Row :=
  (chargedOriginalRowSpace m P).subtype.comp (chargedPowerRowCoordinates m P κ c he)

theorem row_basis (he : κ = P-c*((m+2:ℕ):ℂ)) (b : Label (m+2)) :
    rowMap m P κ c he (Pi.single b 1) = powerBasis κ c b := by
  have h :
      chargedCoefficientPolynomial (fun i => (Pi.single b 1 : Label (m+2) → ℂ) (0,i)) =
        chargedBasisF b ∧
      chargedCoefficientPolynomial (fun i => (Pi.single b 1 : Label (m+2) → ℂ) (1,i)) =
        chargedBasisG b := by
    obtain ⟨k,j⟩ := b
    have hk : k=0 ∨ k=1 := by omega
    rcases hk with rfl|rfl <;>
      simp [chargedCoefficientPolynomial,chargedBasisF,chargedBasisG,Pi.single_apply,apply_ite,
        ite_mul]
  simp only [rowMap,LinearMap.comp_apply,Submodule.subtype_apply,chargedPowerRowCoordinates,
    LinearMap.coe_mk,AddHom.coe_mk,h.1,h.2]
  rfl

theorem row_expansion (he : κ = P-c*((m+2:ℕ):ℂ)) (hκ : κ ≠ 0) (r : Row)
    (hr : r ∈ chargedOriginalRowSpace m P) :
    ∃ x : Label (m+2) → ℂ, r = ∑ b, x b • powerBasis κ c b := by
  obtain ⟨x,hx⟩ := (chargedPowerRowCoordinates_bijective m P κ c he hκ).surjective ⟨r,hr⟩
  have hs : ∑ b, x b • (Pi.single b 1 : Label (m+2) → ℂ) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  refine ⟨x,?_⟩
  have h : rowMap m P κ c he x = r := congrArg Subtype.val hx
  rw [← h]
  simpa only [map_sum,map_smul,row_basis] using congrArg (rowMap m P κ c he) hs.symm

abbrev Probe := Row →ₗ[ℂ] ℂ

def sample {n : ℕ} (Y : Fin n → Row) (L : Fin n → Probe) :=
  (Matrix.of fun i j => L j (Y i)).det

def test {n : ℕ} (L : Fin n → Probe) (κ c : ℂ) (T : Tensor a n) : ℂ :=
  chargedB02CovectorEval (fun i b => L i (powerBasis κ c b)) T

theorem lifted_rows (he : κ = P-chargedPowerC p*((m+2:ℕ):ℂ)) (hκ : κ ≠ 0)
    (Y : Fin (q+1) → Row) (hY : ∀ i, Y i ∈ chargedOriginalRowSpace m P) :
    ∃ T : Tensor (m+2) (q+1), chargedTensorAlt T ∧
      chargedPowerProjectionLinear p κ (chargedPowerC p) T = localDet p Y ∧
      ∀ L, test L κ (chargedPowerC p) T = sample Y L := by
  choose x hx using fun i => row_expansion he hκ _ (hY i)
  let A := Matrix.of x
  have hy : Y = fun i => ∑ b, A i b • powerBasis κ (chargedPowerC p) b := funext hx
  refine ⟨chargedWedgeTensor A,chargedWedgeTensor_alt _,?_,?_⟩
  · rw [hy,localDet_power]
    rfl
  · intro L
    rw [test,chargedB02CovectorEval_wedge,sample,hy]
    congr 1
    ext i j
    simp [Matrix.mul_apply,map_sum]

end
end FQHEResearch.ChargedC02
