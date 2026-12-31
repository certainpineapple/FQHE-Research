import FQHEResearch.ChargedF06Penalty
import FQHEResearch.ChargedF06Nested
import FQHEResearch.ChargedF04Body

/-! Paper IV, IV.2. A finite positive sum on proper subsets, a scalar
and a possible full-system form. Full-system terms can be added together.
A single witness at the last proper cut suffices for a sharp minimum. -/

namespace FQHEResearch.OrderJump
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA02FluxBasis
open JainA08Occupation ParticleSupport

variable {n p M : ℕ}

def orders (p M : ℕ) (S : Submodule ℂ (P n)) : Set ℕ :=
  {b | ∃ (ι : Type) (_ : Fintype ι) (H : Interaction n ι) (A : Positive n),
    H.atMost b ∧ (b < n+1 → ∀ f, A.value f = 0) ∧
    ∀ f ∈ FluxSpace n M, Statistics p f → (H.energy f + A.value f = 0 ↔ f ∈ S)}

noncomputable def emptyInteraction (n : ℕ) : Interaction n Empty where
  term := Empty.elim
  scalar := 0
  nonneg := le_rfl
  normSq := (fullPenalty ⊥).value
  definite f := by
    rw [lt_iff_le_and_ne, and_iff_right ((fullPenalty ⊥).nonneg f), ne_comm]
    exact not_congr ((fullPenalty_zero ⊥ f).trans (Submodule.mem_bot ℂ))
  at_zero := Positive.zero _

theorem order_upper (p M : ℕ) (S : Submodule ℂ (P n)) : n+1 ∈ orders p M S := by
  refine ⟨Empty,inferInstance,emptyInteraction n,fullPenalty S,fun i => i.elim,
    fun h => (lt_irrefl _ h).elim,?_⟩
  intro f _ _
  have hz : (emptyInteraction n).energy f = 0 := by
    simp [Interaction.energy,emptyInteraction]
  rw [hz,zero_add,fullPenalty_zero]

theorem minimum_of_last {S : Submodule ℂ (P (n+1))} (hs : S ≠ ⊥)
    (hphys : ∀ f ∈ S, f ∈ FluxSpace (n+1) M ∧ Statistics p f)
    {F : P (n+1)} (hm : F ∈ FluxSpace (n+1) M) (hf : Statistics p F) (hout : F ∉ S)
    (hin : ∀ e : Split (n+1) 0 n, ∀ d, coefficient e d F ∈ support e S) :
    IsLeast (orders p M S) (n+2) := by
  refine ⟨order_upper _ _ _,?_⟩
  rintro b ⟨ι,hι,H,A,hb,ha,hsel⟩
  by_contra! h
  have hz (f) (hM : f ∈ FluxSpace (n+1) M) (hstat : Statistics p f) :
      H.energy f = 0 ↔ f ∈ S := by
    simpa only [ha h f,add_zero] using hsel f hM hstat
  apply hout
  apply (hz _ hm hf).mp
  have hlast (e : Split (n+1) 0 n) :=
    (support_line_le e F (support e S)).mpr (hin e)
  exact H.transfer hb hs (T:=Submodule.span ℂ {F})
    (fun g _ => proper_from_last hlast g)
    (fun f h => (hz f (hphys f h).1 (hphys f h).2).mpr h)
    F (Submodule.subset_span (Set.mem_singleton _))

end FQHEResearch.OrderJump
