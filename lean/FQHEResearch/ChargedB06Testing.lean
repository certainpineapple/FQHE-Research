import FQHEResearch.ChargedB06Spectators

/-! The spectator support cutoff in the rank certificate loses
no equation. B.20 is therefore valid in both directions for the
entire family of polynomial coefficient tests. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainPhysicalCalibration

variable {n f D : ℕ} {v : P (n+5)}

theorem Leading.corner_allowed (h : Leading f D v) (s : Fin n → ℕ)
    (a b : Bool) (hc : readCorner v s (bit a) (bit b) ≠ 0) :
    Allowed f (D-18) 0 1 0 (D-18) s := by
  have hh := h.support _ hc
  change Allowed f D 0 1 0 D (exponent s (bit a) (bit b)) at hh
  refine ⟨?_,?_,?_⟩
  · intro i
    simpa [exponent] using hh.bound (Fin.castAdd 6 i)
  · have he := hh.degree
    rw [Fin.sum_univ_add] at he
    have hd : ∑ i : Fin 6, exponent s (bit a) (bit b) (Fin.natAdd n i) = 18 := by
      simp only [exponent,Fin.append_right]
      cases a <;> cases b <;> decide
    rw [hd] at he
    simp only [exponent,Fin.append_left] at he
    omega
  · intro S hS
    let e : Fin n ↪ Fin (n+6) := Fin.castAddEmb 6
    have ho := hh.order (S.map e) hS.map
    rw [Finset.card_map,Finset.sum_map] at ho
    have he (i : Fin n) : e i = Fin.castAdd 6 i := rfl
    simpa [he,exponent] using ho

theorem Leading.unrestricted_test (h : Leading f D v) (p : ℕ) :
    TestAll p f D v ↔ ∀ s, leadingTest p v s = 0 := by
  refine ⟨fun ht s => ?_,fun ht s _ => ht s⟩
  by_cases hs : Allowed f (D-18) 0 1 0 (D-18) s
  · exact ht s hs
  have hz (a b : Bool) : readCorner v s (bit a) (bit b) = 0 :=
    not_ne_iff.mp fun hn => hs (h.corner_allowed s a b hn)
  erw [leadingTest,hz false false,hz false true,hz true false,hz true true]
  simp [restored]

theorem Leading.base_test (h : Leading f D v) (r : ℕ) (s : Fin n → ℕ) :
    observe (↑(r+1:ℕ)) r 0 v (fun i => s i) = leadingTest (r+1) v s := by
  unfold observe
  dsimp only
  erw [base_corner h s false false, base_corner h s false true,
    base_corner h s true false, base_corner h s true true]
  simp [leadingTest,restored,bit]

theorem Leading.test_iff (h : Leading f D v) (hn : n = 1 ∨ n = 2) (r : ℕ) :
    TestAll (r+1) f D v ↔ ∀ s, observe (↑(r+1:ℕ)) 0 r (dress (n+5) (r+1) v) s = 0 := by
  rw [h.peel hn,zero_add,h.unrestricted_test]
  constructor
  · intro ht s
    by_cases hs : ∀ i, 0 ≤ s i
    · have he : (fun i => ((s i).toNat:ℤ)) = s := funext fun i => Int.toNat_of_nonneg (hs i)
      rw [← he,h.base_test,ht]
    · obtain ⟨i,hi⟩ := not_forall.mp hs
      exact negative_observe _ _ _ _ _ i (lt_of_not_ge hi)
  · intro ht s
    rw [← h.base_test]
    exact ht _

end FQHEResearch.ChargedB06
