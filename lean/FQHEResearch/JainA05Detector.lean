import FQHEResearch.JainA05RankStabilityPure

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

/-! §12 and A10. For k = q+1 groups use the order
u₀,v₀,u₁,v₁,...,u_{k-1},v_{k-1},z₀,...,z_{k-1}.
The last k variables are the input to the local operator. -/

abbrev ambient (q : ℕ) := q + 2*(q+1)
abbrev Choices (q : ℕ) := Fin (q+1) → Perm (Fin 3)

variable {q : ℕ}

def split (q : ℕ) : Split (ambient q) (2*q+1) q :=
  (finCongr (by unfold ambient; omega :
    ambient q+1 = (2*q+1+1)+(q+1))).trans finSumFinEquiv.symm

def slot (i : Fin (q+1)) (j : Fin 3) : Fin (ambient q + 1) :=
  ⟨if j = 0 then 2*(q+1)+i.val else 2*i.val+j.val-1, by unfold ambient; split <;> omega⟩

theorem slot_injective {i i' : Fin (q+1)} {j j' : Fin 3}
    (h : slot i j = slot i' j') : i = i' ∧ j = j' := by
  have he := congrArg Fin.val h
  simp only [slot] at he
  split_ifs at he <;> omega

noncomputable def slots (q : ℕ) : Fin (q+1) × Fin 3 ≃ Fin (ambient q + 1) :=
  Equiv.ofBijective (fun x => slot x.1 x.2) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => Prod.ext (slot_injective h).1 (slot_injective h).2, ?_⟩
    simp only [Fintype.card_prod,Fintype.card_fin,ambient]
    omega)

def ell (p : ℕ) := if p = 1 then 0 else 1

def order (p : ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then 0 else if j = 1 then ell p else ell p + (p-1)

noncomputable def centers (w : Fin (q+1) → ℂ) (l : Fin (ambient q + 1)) :=
  w ((slots q).symm l).1

noncomputable def exponent (p : ℕ) (σ : Choices q) : Fin (ambient q + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l =>
    order p (σ ((slots q).symm l).1 ((slots q).symm l).2)

@[simp] theorem centers_slot (w : Fin (q+1) → ℂ) (i : Fin (q+1)) (j : Fin 3) :
    centers w (slot i j) = w i := by
  change w ((slots q).symm (slots q (i,j))).1 = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem exponent_slot (p : ℕ) (σ : Choices q) (i : Fin (q+1)) (j : Fin 3) :
    exponent p σ (slot i j) = order p (σ i j) := by
  change order p (σ ((slots q).symm (slots q (i,j))).1
    ((slots q).symm (slots q (i,j))).2) = _
  rw [Equiv.symm_apply_apply]

noncomputable def shift (w : Fin (q+1) → ℂ) : P q →ₐ[ℂ] P q :=
  aeval (fun i => C (w i) + X i)

noncomputable def weight (p : ℕ) (σ : Choices q) : ℂ :=
  ∏ i, ((Perm.sign (σ i) : ℤ) : ℂ) ^ (p-1)

/-- The exchange-weighted detector of §12, with the p=1 specialization. -/
noncomputable def detector (p : ℕ) (w : Fin (q+1) → ℂ) : P (ambient q) →ₗ[ℂ] ℂ :=
  ∑ σ : Choices q, weight p σ •
    (lcoeff ℂ (exponent p σ)).comp (shift (centers w)).toLinearMap

theorem detector_apply (p : ℕ) (w : Fin (q+1) → ℂ) (F : P (ambient q)) :
    detector p w F =
      ∑ σ : Choices q, weight p σ * coeff (exponent p σ) (shift (centers w) F) := by
  simp only [detector,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]
  rfl

end FQHEResearch.JainA05Detector
