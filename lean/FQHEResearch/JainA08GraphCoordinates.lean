import FQHEResearch.JainA08GraphBasis

/-! The triangular coordinate algorithm of §24. U₀ denotes the exact
quotient by the common Vandermonde factor. The pairing readout of Uᵢ
recovers its next scalar coordinate, then Uᵢ₊₁ subtracts that multiple. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02PhysicalDelta

variable {N n p : ℕ} {hN : N + 1 = 2*n}

noncomputable def coordinate (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (i : Layers n) : ℂ :=
  (graphBasis hN p hp).repr f i

noncomputable def tailPoly (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (k : ℕ) : P N :=
  ∑ j : Layers n, if k ≤ j.val then coordinate hp f j • residual hN j else 0

theorem graph_expansion (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) :
    f.val = ∑ i, coordinate hp f i • graph hN p i := by
  have H := congrArg (algebraicZeroSpace N n p hN).subtype
    ((graphBasis hN p hp).sum_repr f)
  simpa only [map_sum, map_smul, Submodule.subtype_apply, graphBasis_apply, coordinate] using H.symm

theorem tail_initial (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) :
    f.val = Delta N ^ (p-1) * tailPoly hp f 0 := by
  rw [graph_expansion hp f]
  simp only [tailPoly, Nat.zero_le, if_true, Finset.mul_sum, mul_smul_comm, graph, state, residual]

theorem tail_final (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) :
    tailPoly hp f ((n+1)/2) = 0 :=
  Finset.sum_eq_zero (fun i _ => if_neg (not_le_of_lt i.isLt))

theorem tail_next (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (i : Layers n) :
    tailPoly hp f (i.val+1) = tailPoly hp f i.val - coordinate hp f i • residual hN i := by
  symm
  apply sub_eq_iff_eq_add.mpr
  have H (j : Layers n) :
      (if i.val ≤ j.val then coordinate hp f j • residual hN j else 0) =
      (if i.val+1 ≤ j.val then coordinate hp f j • residual hN j else 0) +
        (if j = i then coordinate hp f i • residual hN i else 0) := by
    by_cases e : j = i
    · subst j; simp
    have hn : j.val ≠ i.val := fun h => e (Fin.ext h)
    simp only [if_neg e, add_zero, show i.val+1 ≤ j.val ↔ i.val ≤ j.val by omega]
  unfold tailPoly
  simp only [H, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- This holds for arbitrary paired inputs, including independent indeterminates. -/
theorem tail_paired {J R : Type*} [Fintype J] [CommRing R] [Algebra ℂ R]
    (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (i : Layers n)
    (z : Fin (N+1) → R) (d : J × Bool ↪ Fin (N+1)) (hd : ∀ j, z (d (j,false)) = z (d (j,true)))
    (hc : Fintype.card J = n - i.val) :
    MvPolynomial.aeval z (tailPoly hp f i.val) =
      coordinate hp f i • MvPolynomial.aeval z (residual hN i) := by
  rw [tailPoly, map_sum, Finset.sum_eq_single i]
  · rw [if_pos le_rfl, map_smul]
  · intro j _ hji
    have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    split
    · have hj := row_size j
      rw [map_smul, residual, above_pairs _ z d hd (by omega), smul_zero]
    · exact map_zero _
  · exact fun he => (he (Finset.mem_univ _)).elim

theorem coordinate_ratio {J : Type*} [Fintype J]
    (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (i : Layers n)
    (z : Fin (N+1) → ℂ) (d : J × Bool ↪ Fin (N+1)) (hd : ∀ j, z (d (j,false)) = z (d (j,true)))
    (hc : Fintype.card J = n - i.val) (hne : MvPolynomial.aeval z (residual hN i) ≠ 0) :
    coordinate hp f i = MvPolynomial.aeval z (tailPoly hp f i.val) /
      MvPolynomial.aeval z (residual hN i) :=
  (eq_div_iff hne).mpr (tail_paired hp f i z d hd hc).symm

/-- A fixed polynomial readout with a provably nonzero denominator. -/
theorem coordinate_iff (hp : 1 ≤ p) (f : algebraicZeroSpace N n p hN) (i : Layers n) (c : ℂ) :
    readout (frame hN i) (tailPoly hp f i.val) =
      c • readout (frame hN i) (residual hN i) ↔ coordinate hp f i = c := by
  let e := frame hN i
  let z := fun j => liftInt (line (e.symm j))
  have hd (s : Slot i.val (remainder i)) :
      z (e (pairEmb (s,false))) = z (e (pairEmb (s,true))) := by
    simp only [z, e.symm_apply_apply]; rfl
  have H := tail_paired hp f i z (pairEmb.trans e.toEmbedding) hd
    (by rw [card_slot]; have := row_size i; omega)
  change readout e _ = _ • readout e _ at H
  rw [H]
  constructor
  · intro h
    have hz : (coordinate hp f i - c) • readout e (residual hN i) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (diagonal e))
  · intro h; rw [h]

end FQHEResearch.JainA08Graph
