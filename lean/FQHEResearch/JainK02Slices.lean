import FQHEResearch.JainK02Multiplier
import FQHEResearch.JainA05Uniform

/-! Paper II, H1. Relate the spectator and homogeneous-component
conventions to the labelled row matrices, preserving all exponents. -/

open MvPolynomial
namespace FQHEResearch.JainK02Slices
open FQHEResearch
open JainK01Restriction JainK01Allowed JainK01Local JainK01Projection JainK01Height
open JainK02Multiplier JainA02RelativeIdeal JainA05RankStability.Exterior
open JainA05Detector JainA05CoefficientDegree JainA02FluxBasis

variable {N n k p u : ℕ}

def swapSplit (e : Split N u k) : Fin (N+1) ≃ Fin (k+1) ⊕ Fin (u+1) :=
  e.trans (Equiv.sumComm _ _)

theorem coordinates_coefficient (e : Split N u k) (a : Exp u) (F : P N) :
    JainK01Tensor.coordinates k (coefficient e a F) =
      extract (swapSplit e) a (JainK01Tensor.coordinates N F) := by
  funext b
  let d := JainK01Tensor.exponent (join (swapSplit e) b a)
  have ho : restrictExp (outIdx e) d = a := by
    ext i
    change join (swapSplit e) b a (outIdx e i) = a i
    simp [join,swapSplit,outIdx]
  have hi : restrictExp (inIdx e) d = JainK01Tensor.exponent b := by
    ext i
    change join (swapSplit e) b a (inIdx e i) = b i
    simp [join,swapSplit,inIdx]
  change coeff (JainK01Tensor.exponent b) _ = coeff d F
  rw [coeff_separate e d,ho,hi]

theorem wave_mem (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p)
    (e : Split N u k) (a : Exp u) :
    coefficient e a (wave s p).val ∈ space k p := by
  rw [space,Submodule.mem_comap,coordinates_coefficient]
  exact wave_restrict _ s hn hp _

theorem component (t : ℕ) {F : P k} (hf : F ∈ space k p) :
    homogeneousComponent t F ∈ D k p t := by
  have he : homogeneousComponent t F = JainA09Slice.slice Finset.univ t F := by
    ext d
    rw [coeff_homogeneousComponent,degree_eq_sum,JainA09Slice.coeff_slice]
    rfl
  rw [he]
  exact slice_mem t hf

theorem homogeneous (s : Shell N n) (hn : 3 ≤ n) (p : ℕ) :
    IsHomogeneous (wave s p).val ((N+1)*flux n p/2) := by
  intro d hd
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  rw [degree_eq_sum]
  have he : JainK01Tensor.exponent (N:=N) d = d := by ext i; rfl
  have h := wave_degree s hn p d (by
    change coeff (JainK01Tensor.exponent (N:=N) d) _ ≠ 0
    rw [he]
    exact hd)
  rw [← h,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

noncomputable def supportSpace (s : Shell N n) (p : ℕ) (e : Split N u k) (t : ℕ) :
    Submodule ℂ (P k) :=
  Submodule.span ℂ (Set.range (fun a => homogeneousComponent t (coefficient e a (wave s p).val)))

theorem support_le (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) (e : Split N u k) (t : ℕ) :
    supportSpace s p e t ≤ D k p t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact component _ (wave_mem s hn hp _ _)

end FQHEResearch.JainK02Slices
