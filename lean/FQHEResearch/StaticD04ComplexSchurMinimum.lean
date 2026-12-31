import FQHEResearch.StaticD03Block
import Mathlib.Data.Complex.Basic

/-! A real constrained Schur minimum is the exact complex Hermitian
minimum once its real matrix is established. Imaginary high-LL lifts
cannot lower the value; no additional restriction on physical lifts. -/
namespace FQHEResearch.StaticD04.ChartBinding
open StaticD03 Set
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def fixedComplex (L : Set ι) (a : ι → ℝ) : Set (ι → ℂ) :=
  {z | ∀ i∈L,z i=(a i:ℂ)}

def bothComplex (L : Set ι) (R : Set κ) (a : ι → ℝ) (b : κ → ℝ) :
    Set (ι → κ → ℂ) :=
  {z | ∀ i∈L,∀ j∈R,z i j=(a i*b j:ℝ)}

def complexCost (Q : (ι → ℝ) → ℝ) (z : ι → ℂ) : ℝ :=
  Q (fun i=>(z i).re)+Q (fun i=>(z i).im)

def complexJointCost (Q : (ι → κ → ℝ) → ℝ) (z : ι → κ → ℂ) : ℝ :=
  Q (fun i j=>(z i j).re)+Q (fun i j=>(z i j).im)

theorem exact_complex_fixed_minimum (Q : (ι → ℝ) → ℝ) (hQ : Form Q)
    (L : Set ι) (a : ι → ℝ) :
    minimum (complexCost Q) (fixedComplex L a) = minimum Q (fixed L a) := by
  apply le_antisymm
  · apply le_minimum (q:=Q) (S:=fixed L a) ⟨a,show a∈fixed L a from fun _ _=>rfl⟩
    intro x hx
    let z : ι → ℂ := fun i=>x i
    have hz : z∈fixedComplex L a := by
      intro i hi
      exact congrArg Complex.ofReal (hx i hi)
    have hm := minimum_le (fun y _=>add_nonneg (hQ.nonneg _) (hQ.nonneg _)) hz
      (q:=complexCost Q)
    have hzero : Q (fun _=>0)=0 := hQ.zero
    simpa [complexCost,z,hzero] using hm
  · apply le_minimum (q:=complexCost Q) (S:=fixedComplex L a)
      ⟨fun i=>(a i:ℂ),show (fun i=>(a i:ℂ))∈fixedComplex L a from fun _ _=>rfl⟩
    intro z hz
    have hr : (fun i=>(z i).re)∈fixed L a := by
      intro i hi
      simpa using congrArg Complex.re (hz i hi)
    exact (minimum_le (fun y _=>hQ.nonneg y) hr).trans
      (le_add_of_nonneg_right (hQ.nonneg _))

theorem exact_complex_both_minimum (Q : (ι → κ → ℝ) → ℝ) (hQ : Form Q)
    (L : Set ι) (R : Set κ) (a : ι → ℝ) (b : κ → ℝ) :
    minimum (complexJointCost Q) (bothComplex L R a b) =
      minimum Q (both L R a b) := by
  apply le_antisymm
  · apply le_minimum (both_nonempty L R a b)
    intro x hx
    let z : ι → κ → ℂ := fun i j=>x i j
    have hz : z∈bothComplex L R a b := by
      intro i hi j hj
      exact congrArg Complex.ofReal (hx i hi j hj)
    have hm := minimum_le (fun y _=>add_nonneg (hQ.nonneg _) (hQ.nonneg _)) hz
      (q:=complexJointCost Q)
    have hzero : Q (fun _ _=>0)=0 := hQ.zero
    simpa [complexJointCost,z,hzero] using hm
  · apply le_minimum (q:=complexJointCost Q) (S:=bothComplex L R a b)
      ⟨fun i j=>((a i*b j:ℝ):ℂ),show (fun i j=>((a i*b j:ℝ):ℂ))∈bothComplex L R a b from fun _ _ _ _=>rfl⟩
    intro z hz
    have hr : (fun i j=>(z i j).re)∈both L R a b := by
      intro i hi j hj
      simpa using congrArg Complex.re (hz i hi j hj)
    exact (minimum_le (fun y _=>hQ.nonneg y) hr).trans
      (le_add_of_nonneg_right (hQ.nonneg _))

theorem exact_complex_plane_gap (A : Block ι) (B : Block κ) :
    minimum (complexJointCost (Block.internal A B 0))
      (bothComplex A.low B.low A.input B.input) / (A.normSq 0*B.normSq 0) -
    minimum (complexCost (A.contact 0)) (fixedComplex A.low A.input) / A.normSq 0 =
      Block.plane A B-A.alone := by
  rw [exact_complex_both_minimum _ (Block.internal_form A B),
    exact_complex_fixed_minimum _ A.planar]
  rfl

end
end FQHEResearch.StaticD04.ChartBinding
