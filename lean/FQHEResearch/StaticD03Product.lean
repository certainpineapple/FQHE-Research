import FQHEResearch.StaticD03Min

/-! The separated three-by-two problem. Coordinates need not have unit norm.
Choose the first low direction at the south pole along b, retaining all other
low constraints at both poles. -/

namespace FQHEResearch.StaticD03
open Set
noncomputable section

variable {ι κ : Type*}

def fixed (L : Set ι) (a : ι → ℝ) : Set (ι → ℝ) := {x | ∀ i ∈ L, x i = a i}

def both (L : Set ι) (R : Set κ) (a : ι → ℝ) (b : κ → ℝ) : Set (ι → κ → ℝ) :=
  {x | ∀ i ∈ L, ∀ j ∈ R, x i j = a i * b j}

theorem fixed_closed (L : Set ι) (a : ι → ℝ) : IsClosed (fixed L a) := by
  simp only [fixed, setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply i) continuous_const

theorem both_closed (L : Set ι) (R : Set κ) (a : ι → ℝ) (b : κ → ℝ) :
    IsClosed (both L R a b) := by
  simp only [both, setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply j).comp (continuous_apply i)) continuous_const

def tensor (x : ι → ℝ) (y : κ → ℝ) : ι → κ → ℝ := fun i j => x i * y j

theorem tensor_mem {L : Set ι} {R : Set κ} {a x : ι → ℝ} {b y : κ → ℝ}
    (hx : x ∈ fixed L a) (hy : y ∈ fixed R b) : tensor x y ∈ both L R a b := by
  intro i hi j hj
  rw [tensor, hx i hi, hy j hj]

theorem both_nonempty (L : Set ι) (R : Set κ) (a : ι → ℝ) (b : κ → ℝ) :
    (both L R a b).Nonempty := ⟨tensor a b, fun _ _ _ _ => rfl⟩

variable [Fintype ι] [Fintype κ]
  {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ} {g : ι → ℝ} {h : κ → ℝ}

def mass (g x : ι → ℝ) : ℝ := ∑ i, g i * (x i) ^ 2

/-- H_A ⊗ G_B + G_A ⊗ H_B in orthogonal, unnormalized bases. -/
def joint (A : (ι → ℝ) → ℝ) (B : (κ → ℝ) → ℝ) (g : ι → ℝ) (h : κ → ℝ)
    (x : ι → κ → ℝ) : ℝ :=
  (∑ j, h j * A (fun i => x i j)) + ∑ i, g i * B (x i)

theorem joint_tensor (hA : Form A) (hB : Form B) (g : ι → ℝ) (h : κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    joint A B g h (tensor x y) = mass h y * A x + mass g x * B y := by
  unfold joint mass
  rw [Finset.sum_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [show (fun i => tensor x y i j) = y j • x from funext fun i => mul_comm _ _,
      hA.scale, mul_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    rw [show tensor x y i = x i • y from rfl, hB.scale, mul_assoc]

theorem joint_form (hA : Form A) (hB : Form B) (hg : ∀ i, 0 < g i) (hh : ∀ j, 0 < h j) :
    Form (joint A B g h) where
  cont := by
    unfold joint
    exact (continuous_finset_sum _ fun j _ => continuous_const.mul (hA.cont.comp
      (continuous_pi fun i => (continuous_apply j).comp (continuous_apply i)))).add
      (continuous_finset_sum _ fun i _ => continuous_const.mul (hB.cont.comp (continuous_apply i)))
  scale := by
    intro r x
    unfold joint
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [show (fun i => (r • x) i j) = r • (fun i => x i j) from rfl, hA.scale, mul_left_comm]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Pi.smul_apply, hB.scale, mul_left_comm]
  nonneg := fun x => add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (hh j).le (hA.nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hg i).le (hB.nonneg _))

theorem joint_strict (hA : Form A) (hp : Strict A) (hB : Form B)
    (hg : ∀ i, 0 < g i) (hh : ∀ j, 0 < h j) : Strict (joint A B g h) := by
  intro x hx
  have hne : ∃ j, (fun i => x i j) ≠ 0 := by
    by_contra! hz
    exact hx (funext fun i => funext fun j => congrFun (hz j) i)
  obtain ⟨j, hj⟩ := hne
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun k _ => mul_nonneg (hh k).le (hA.nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hh j) (hp _ hj)⟩)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hg i).le (hB.nonneg _))

end
end FQHEResearch.StaticD03