import FQHEResearch.JainA08GraphEdges

/-! Bounds for every induced subgraph, in particular the orders 2, 6, 11
needed for three, four and five coincident particles. -/

namespace FQHEResearch.JainA08Graph

variable {h r : ℕ}

private theorem even_bound {x y m E : ℕ} (hle : y ≤ x) (he : x+y = 2*m)
    (hb : x*x + y*y + x*y ≤ E + (x+y) + max x y) : 3*m*(m-1) ≤ E := by
  rw [max_eq_left hle] at hb
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show m ≤ x by omega)
  have hy : m = y + t := by omega
  have hv : x*x + y*y + x*y = 3*m*m + t*t := by rw [ht, hy]; ring
  have hs : t ≤ t*t := Nat.le_mul_self t
  rw [hv] at hb
  rw [Nat.mul_sub, Nat.mul_one]
  omega

private theorem odd_bound {x y m E : ℕ} (hle : y ≤ x) (he : x+y = 2*m+1)
    (hb : x*x + y*y + x*y ≤ E + (x+y) + max x y) : 3*m*m-1 ≤ E := by
  rw [max_eq_left hle] at hb
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show m+1 ≤ x by omega)
  have hy : m = y + t := by omega
  have hv : x*x + y*y + x*y = 3*m*m + 3*m + 1 + t*t + t := by rw [ht, hy]; ring
  rw [hv] at hb
  omega

theorem internal_even (S : Finset (Vertex h r)) (m : ℕ) (hs : S.card = 2*m) :
    3*m*(m-1) ≤ internal S := by
  have hc := Finset.card_toLeft_add_card_toRight (u := S)
  have hb := internal_bound S
  rcases le_total S.toRight.card S.toLeft.card with hle | hle
  · exact even_bound hle (hc.trans hs) hb
  · apply even_bound hle (by omega)
    simpa only [Nat.add_comm, Nat.mul_comm, max_comm] using hb

theorem internal_odd (S : Finset (Vertex h r)) (m : ℕ) (hs : S.card = 2*m+1) :
    3*m*m-1 ≤ internal S := by
  have hc := Finset.card_toLeft_add_card_toRight (u := S)
  have hb := internal_bound S
  rcases le_total S.toRight.card S.toLeft.card with hle | hle
  · exact odd_bound hle (hc.trans hs) hb
  · apply odd_bound hle (by omega)
    simpa only [Nat.add_comm, Nat.mul_comm, max_comm] using hb

end FQHEResearch.JainA08Graph
