import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import FQHEResearch.JainElectronicSaturation

open scoped BigOperators
namespace FQHEResearch.JainCrossVandermonde

abbrev Particle (n : ℕ) := Fin n × Bool
abbrev CrossEdge (n : ℕ) :=
  {e : Particle n × Particle n // e.1.1<e.2.1}
abbrev CrossCopy (n k : ℕ) := Fin k × CrossEdge n

def earlier {n k : ℕ} (e : CrossCopy n k) : Particle n := e.2.val.1
def later {n k : ℕ} (e : CrossCopy n k) : Particle n := e.2.val.2

def picked {n k : ℕ} (f : CrossCopy n k → Bool) (e : CrossCopy n k) : Particle n :=
  if f e then earlier e else later e

def contribution {n k : ℕ} (j : ℕ) (f : CrossCopy n k → Bool) (e : CrossCopy n k) : ℕ :=
  if (picked f e).1.val<j then 1 else 0

def lateContribution {n k : ℕ} (j : ℕ) (e : CrossCopy n k) : ℕ :=
  if (later e).1.val<j then 1 else 0

def prefixTotal {n k : ℕ} (j : ℕ) (f : CrossCopy n k → Bool) : ℕ :=
  ∑ e,contribution j f e

def latePrefixTotal (n k j : ℕ) : ℕ :=
  ∑ e : CrossCopy n k,lateContribution j e

theorem crossContribution_minimal {n k : ℕ} (j : ℕ)
    (f : CrossCopy n k → Bool) (e : CrossCopy n k) :
    lateContribution j e≤contribution j f e := by
  have he : (earlier e).1.val<(later e).1.val := e.2.prop
  unfold lateContribution contribution picked
  cases hf : f e
  · simp [hf]
  · simp only [hf,if_pos rfl]
    split_ifs <;> omega

theorem crossPrefix_minimal {n k : ℕ} (j : ℕ) (f : CrossCopy n k → Bool) :
    latePrefixTotal n k j≤prefixTotal j f :=
  Finset.sum_le_sum (fun e _ => crossContribution_minimal j f e)

/-- Exact global even-prefix saturation of the actual cross-pair
Vandermonde expansion forces every cross factor to select its
later particle. In particular no cross-pair derivative coefficient
is concealed in the p→q change. -/
theorem crossPrefix_saturation_forces_late {n k : ℕ}
    (f : CrossCopy n k → Bool)
    (h : ∀ j : ℕ, j≤n → prefixTotal j f=latePrefixTotal n k j) :
    ∀ e,f e=false := by
  intro e
  cases hf : f e
  · rfl
  · let j := (earlier e).1.val+1
    have hle : j≤n := (earlier e).1.isLt
    have hcross : (earlier e).1.val<(later e).1.val := e.2.prop
    have hstrict : lateContribution j e<contribution j f e := by
      have ha : (earlier e).1.val<j := by simp [j]
      have hb : ¬ (later e).1.val<j := by dsimp [j]; omega
      simp [contribution,lateContribution,picked,hf,ha,hb]
    have hs : latePrefixTotal n k j<prefixTotal j f := by
      unfold latePrefixTotal prefixTotal
      exact Finset.sum_lt_sum (fun a _ => crossContribution_minimal j f a)
        ⟨e,Finset.mem_univ e,hstrict⟩
    rw [h j hle] at hs
    exact (Nat.lt_irrefl _ hs).elim

noncomputable def crossTerm (n k : ℕ) (f : CrossCopy n k → Bool) :
    MvPolynomial (Particle n) ℝ :=
  ∏ e : CrossCopy n k, if f e then
    -(MvPolynomial.X (earlier e) : MvPolynomial (Particle n) ℝ)
    else MvPolynomial.X (later e)

noncomputable def crossVandermonde (n k : ℕ) : MvPolynomial (Particle n) ℝ :=
  ∏ e : CrossCopy n k,
    ((MvPolynomial.X (later e) : MvPolynomial (Particle n) ℝ)-MvPolynomial.X (earlier e))

/-- Actual polynomial expansion of all cross factors for all k
copies, including every sign and assignment. -/
theorem crossVandermonde_expansion (n k : ℕ) :
    crossVandermonde n k=∑ f : CrossCopy n k → Bool,crossTerm n k f := by
  classical
  unfold crossVandermonde crossTerm
  rw [← Fintype.prod_sum (fun e : CrossCopy n k => fun b : Bool => if b then -(MvPolynomial.X (earlier e) : MvPolynomial (Particle n) ℝ) else MvPolynomial.X (later e))]
  apply Finset.prod_congr rfl
  intro e _
  simp [Fintype.sum_bool] <;> ring

/-- Under simultaneous prefix saturation the actual cross term is
exactly the later-variable monomial. -/
theorem saturated_crossTerm {n k : ℕ} (f : CrossCopy n k → Bool)
    (h : ∀ j : ℕ,j≤n → prefixTotal j f=latePrefixTotal n k j) :
    crossTerm n k f=∏ e : CrossCopy n k,(MvPolynomial.X (later e) : MvPolynomial (Particle n) ℝ) := by
  simp [crossTerm,crossPrefix_saturation_forces_late f h]

end FQHEResearch.JainCrossVandermonde
