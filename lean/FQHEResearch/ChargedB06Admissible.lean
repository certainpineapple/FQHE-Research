import FQHEResearch.ChargedB06Words

/-! A coordinate-free version of the prefix inequalities. Sorting a
tuple minimizes each partial sum. We prove the recursion by adjoining
one smallest entry and exchanging it into a proposed subset. -/

namespace FQHEResearch.ChargedB06

variable {n f D l k lo d x : ℕ}

structure Allowed (f D l k lo d : ℕ) (a : Fin n → ℕ) : Prop where
  bound : ∀ i, lo ≤ a i ∧ a i ≤ f
  degree : ∑ i, a i = d
  order : ∀ s : Finset (Fin n), s.Nonempty →
    lower (k + s.card - 1) ≤ l + (D-d) + ∑ i ∈ s, a i

theorem Allowed.perm {a : Fin n → ℕ} (h : Allowed f D l k lo d a)
    (σ : Equiv.Perm (Fin n)) : Allowed f D l k lo d (a ∘ σ) := by
  refine ⟨fun i => h.bound _, (Equiv.sum_comp σ a).trans h.degree, ?_⟩
  intro s hs
  simpa only [Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]
    using h.order (s.map σ.toEmbedding) hs.map

def front (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert 0 (s.map (Fin.succEmb n))

theorem front_card (s : Finset (Fin n)) : (front s).card = s.card+1 := by
  simp [front]

theorem front_sum (a : Fin (n+1) → ℕ) (s : Finset (Fin n)) :
    ∑ i ∈ front s, a i = a 0 + ∑ j ∈ s, a j.succ := by
  unfold front
  rw [Finset.sum_insert (by simp), Finset.sum_map]
  rfl

private theorem front_cover (s : Finset (Fin (n+1))) (hs : 0 ∈ s) :
    ∃ u : Finset (Fin n), front u = s := by
  refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ s), ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [front, hs]
  · simp [front]

theorem order_front (a : Fin (n+1) → ℕ) (hmin : ∀ i, a 0 ≤ a i)
    (h : ∀ u, lower (k + (front u).card - 1) ≤ l + (D-d) + ∑ i ∈ front u, a i)
    (s : Finset (Fin (n+1))) (hs : s.Nonempty) :
    lower (k+s.card-1) ≤ l + (D-d) + ∑ i ∈ s, a i := by
  by_cases hz : 0 ∈ s
  · obtain ⟨u,rfl⟩ := front_cover s hz
    exact h u
  obtain ⟨j,hj⟩ := hs
  let t := insert 0 (s.erase j)
  have ht : 0 ∉ s.erase j := fun hi => hz (Finset.mem_of_mem_erase hi)
  obtain ⟨u,hu⟩ := front_cover t (Finset.mem_insert_self _ _)
  have hh := h u
  rw [hu, show t = insert 0 (s.erase j) from rfl, Finset.sum_insert ht,
    Finset.card_insert_of_not_mem ht, Finset.card_erase_add_one hj] at hh
  have := Finset.sum_erase_add _ a hj
  have := hmin j
  omega

def start (f D l n k lo d : ℕ) := max lo (max (d-n*f) (lower k-l-(D-d)))

theorem allowed_zero (a : Fin 0 → ℕ) : Allowed f D l k lo d a ↔ d = 0 := by
  constructor
  · intro h
    simpa using h.degree.symm
  · rintro rfl
    exact ⟨fun i => Fin.elim0 i, by simp, fun s hs => (Fin.elim0 hs.choose)⟩

end FQHEResearch.ChargedB06
