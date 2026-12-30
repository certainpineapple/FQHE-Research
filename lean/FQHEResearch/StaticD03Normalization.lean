import FQHEResearch.StaticD03NormTensor
import FQHEResearch.StaticD03Difference

/-! Normalization of the physical input, evaluated in the full
five-particle basis. This is the denominator of the Schur value. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Block Filter Topology
noncomputable section

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

def productInput (a : ι × κ) := A.input a.1 * B.input a.2

def inputNorm (N : ℕ) :=
  quad (innerEntry (l+1) N) (inside A B N) (productInput A B)

theorem normalization :
    ∀ᶠ N : ℕ in atTop, inputNorm A B N = A.localBlock.normSq (1/N) * B.localBlock.normSq (1/N) := by
  classical
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b =>
    inside_metric A B a b] with N hn
  let t := 1/(N:ℝ)
  have he (a : ι × κ) :
      ∑ b, productInput A B a * innerEntry (l+1) N (inside A B N a) (inside A B N b) *
        productInput A B b =
      A.localBlock.metric t a.1 * A.input a.1 ^ 2 *
        (B.localBlock.metric t a.2 * B.input a.2 ^ 2) := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [hn,if_pos rfl,if_pos rfl,productInput]
      dsimp only [t]
      ring
    · intro b _ hb
      rw [hn]
      by_cases h : a.1 = b.1
      · have h' : a.2 ≠ b.2 := fun he => hb (Prod.ext h he).symm
        simp [h']
      · simp [h]
  unfold inputNorm quad
  rw [Finset.sum_congr rfl (fun a _ => he a), Fintype.sum_prod_type]
  simp only [Block.normSq, mass, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

theorem input_positive : ∀ᶠ N : ℕ in atTop, 0 < inputNorm A B N := by
  have ht := A.localBlock.norm_limit.mul B.localBlock.norm_limit
  have hp := ht.eventually (lt_mem_nhds (mul_pos A.localBlock.norm_pos B.localBlock.norm_pos))
  filter_upwards [hp,normalization A B] with N h he
  rwa [he]

theorem normalized :
    ∀ᶠ N : ℕ in atTop,
      sphereEnergy A B N = minimum (complexEnergy A B N) (lifts A B N) / inputNorm A B N :=
  (normalization A B).mono fun _ he => by rw [sphereEnergy,he]

end
end FQHEResearch.StaticD03.Sphere