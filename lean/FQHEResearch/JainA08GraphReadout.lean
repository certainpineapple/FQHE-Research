import FQHEResearch.JainA08GraphPositive

/-! Pair substitutions, including the sum over all physical labellings. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal

variable {N h r h' r' : ℕ}

noncomputable def liftInt : Polynomial ℤ →+* Polynomial ℂ :=
  Polynomial.mapRingHom (Int.castRingHom ℂ)

noncomputable def readout (e : Vertex h r ≃ Fin (N+1)) : P N →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun i => liftInt (line (e.symm i))

theorem readout_term (e : Vertex h r ≃ Fin (N+1)) (d : Vertex h' r' ≃ Fin (N+1)) :
    readout e (term d) = raw (fun v => liftInt (line (e.symm (d v)))) := by
  simp only [readout, term, raw, map_prod, map_pow, map_sub, MvPolynomial.aeval_X]

def pull (e : Vertex h r ≃ Fin (N+1)) (σ : Equiv.Perm (Fin (N+1))) :
    Equiv.Perm (Vertex h r) := ((e.trans σ).trans e.symm).symm

theorem readout_eq (e : Vertex h r ≃ Fin (N+1)) :
    readout e (G e) = liftInt (∑ σ, reading (pull e σ)) := by
  rw [G, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [readout_term]
  simp only [reading, raw, map_prod, map_pow, map_sub]
  rfl

theorem diagonal (e : Vertex h r ≃ Fin (N+1)) : readout e (G e) ≠ 0 := by
  have hpos : 0 < ∑ σ, test (pull e σ) := by
    apply Finset.sum_pos' (fun σ _ => test_nonneg _)
    refine ⟨1, Finset.mem_univ _, ?_⟩
    have he : pull e 1 = Equiv.refl _ := by
      ext v
      change e.symm (e v) = v
      exact e.symm_apply_apply v
    rw [he]
    exact test_positive
  have hi : Function.Injective liftInt :=
    Polynomial.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
  rw [readout_eq]
  intro hz
  have he := hi (hz.trans (map_zero liftInt).symm)
  unfold test at hpos
  rw [← Finset.mul_sum, ← Polynomial.finset_sum_coeff, he] at hpos
  simp at hpos

/-- Pairing above the permitted layer vanishes identically, with arbitrary
values for the paired coordinates and all other spectator variables. -/
theorem above_pairs {J R : Type*} [Fintype J] [CommRing R] [Algebra ℂ R]
    (e : Vertex h r ≃ Fin (N+1)) (z : Fin (N+1) → R)
    (d : J × Bool ↪ Fin (N+1)) (hd : ∀ j, z (d (j,false)) = z (d (j,true)))
    (hc : 1+h+r < Fintype.card J) : MvPolynomial.aeval z (G e) = 0 := by
  rw [G, map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  let τ := e.trans σ
  have hy := too_many (d.trans τ.symm.toEmbedding) (fun v => z (τ v))
    (fun j => by simpa using hd j) hc
  simp only [term, raw, map_prod, map_pow, map_sub, MvPolynomial.aeval_X]
  exact hy

theorem above (e : Vertex h r ≃ Fin (N+1)) (d : Vertex h' r' ≃ Fin (N+1))
    (hc : 1+h'+r' < 1+h+r) : readout e (G d) = 0 := by
  apply above_pairs d _ (pairEmb.trans e.toEmbedding) _ (hc.trans_eq card_slot.symm)
  intro j
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rfl

end FQHEResearch.JainA08Graph
