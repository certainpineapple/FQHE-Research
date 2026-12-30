import FQHEResearch.ChargedB06Sample
import FQHEResearch.ChargedB06Corners
import FQHEResearch.JainA01LocalRieszDirection

/-! Polynomial-coordinate frame for the six distinguished particles.
The remaining n labels are spectator coordinates. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA01LocalRieszDirection JainPhysicalCalibration
open JainSixEndpointNative JainActualLocalFunctional JainOrderedParticle JainSixDirectionPolynomials

variable {n : ℕ}

def splitSix (n : ℕ) : Fin (n+6) ≃ Fin 6 ⊕ Fin n :=
  (finCongr (Nat.add_comm n 6)).trans finSumFinEquiv.symm

def inside (n : ℕ) : Fin 6 ↪ Fin (n+6) :=
  Function.Embedding.inl.trans (splitSix n).symm.toEmbedding

def outside (n : ℕ) : Fin n ↪ Fin (n+6) :=
  Function.Embedding.inr.trans (splitSix n).symm.toEmbedding

@[simp] theorem inside_val (i : Fin 6) : (inside n i).val = i.val := rfl
@[simp] theorem outside_val (i : Fin n) : (outside n i).val = 6+i.val := rfl

theorem cases_six (i : Fin (n+6)) :
    (∃ j, i = inside n j) ∨ (∃ j, i = outside n j) := by
  obtain ⟨j,rfl⟩ := (splitSix n).symm.surjective i
  cases j with
  | inl j => exact Or.inl ⟨j,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

def core (r : ℕ) (a b : ℤ) : Fin 6 → ℤ :=
  ![0,r,2*(r:ℤ)+2+a,3*(r:ℤ)+4-a,4*(r:ℤ)+5+b,5*(r:ℤ)+7-b]

def target (r : ℕ) (a b : ℤ) (s : Fin n → ℤ) : Fin (n+6) → ℤ :=
  Sum.elim (core r a b) s ∘ splitSix n

@[simp] theorem target_in (r : ℕ) (a b : ℤ) (s : Fin n → ℤ) (i : Fin 6) :
    target r a b s (inside n i) = core r a b i := by
  change Sum.elim _ _ (splitSix n ((splitSix n).symm (.inl i))) = _
  rw [Equiv.apply_symm_apply]; rfl

@[simp] theorem target_out (r : ℕ) (a b : ℤ) (s : Fin n → ℤ) (i : Fin n) :
    target r a b s (outside n i) = s i := by
  change Sum.elim _ _ (splitSix n ((splitSix n).symm (.inr i))) = _
  rw [Equiv.apply_symm_apply]; rfl

noncomputable def cornerAt (v : P (n+5)) (r : ℕ) (s : Fin n → ℤ) (a b : ℤ) :=
  sample v (target r a b s)

theorem core_label (r : ℕ) (a b : Bool) (i : Fin 6) :
    core r (bit a) (bit b) i = (label16 (r+1) a b i : ℤ) := by
  fin_cases i <;> cases a <;> cases b <;>
    simp [core,label16,exp6_apply,eq16Six,endpointColFrame,particleEquiv,particleAt,bit] <;> omega

theorem base_corner {v : P (n+5)} {f D : ℕ} (hv : Leading f D v)
    (s : Fin n → ℕ) (a b : Bool) :
    cornerAt v 0 (fun i => s i) (bit a) (bit b) = readCorner v s (bit a) (bit b) := by
  let σ : Equiv.Perm (Fin (n+6)) := (splitSix n).trans
    ((Equiv.sumComm (Fin 6) (Fin n)).trans finSumFinEquiv)
  have he : target 0 (bit a) (bit b) (fun i => s i) =
      fun i => ((exponent s (bit a) (bit b) ∘ σ) i : ℤ) := by
    funext i
    rcases cases_six i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · have hu : σ (inside n j) = Fin.natAdd n j := by
        change finSumFinEquiv ((Equiv.sumComm _ _) (splitSix n ((splitSix n).symm (.inl j)))) = _
        rw [Equiv.apply_symm_apply]; rfl
      rw [target_in,Function.comp_apply,hu,exponent,Fin.append_right]
      fin_cases j <;> cases a <;> cases b <;> decide
    · have hu : σ (outside n j) = Fin.castAdd 6 j := by
        change finSumFinEquiv ((Equiv.sumComm _ _) (splitSix n ((splitSix n).symm (.inr j)))) = _
        rw [Equiv.apply_symm_apply]; rfl
      rw [target_out,Function.comp_apply,hu,exponent,Fin.append_left]
  rw [cornerAt,he,sample_nat,readCorner]
  simpa only [hv.sym] using coeff_permute v σ (exponent s (bit a) (bit b))

end FQHEResearch.ChargedB06
