import FQHEResearch.ChargedB09Ket

/-! A zero sparse lowering certifies every equation of the input
raising map, including targets absent from the witness. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K]

theorem pairing_add (x y : ℕ → K) (u : List Term) :
    pairing (fun j => x j + y j) u = pairing x u + pairing y u := by
  induction u with
  | nil => simp [pairing]
  | cons t ts ih =>
    simp only [pairing, ih, mul_add]
    rw [add_add_add_comm]

theorem pairing_times (x : ℕ → K) (c : K) (u : List Term) :
    pairing (fun j => c * x j) u = c * pairing x u := by
  induction u with
  | nil => simp [pairing]
  | cons t ts ih => simp only [pairing, ih, mul_add, mul_left_comm]

theorem pairing_zero (u : List Term) :
    pairing (fun _ => (0 : K)) u = 0 := by
  induction u <;> simp_all [pairing]

theorem ket_cons (t : Term) (ts : List Term) :
    ket K (t :: ts) = fun j => (t.2 : K) * delta t.1 j + ket K ts j := by
  funext j
  rw [ket, pairing]
  have he : delta (K:=K) j t.1 = delta t.1 j := by
    by_cases h : j = t.1
    · rw [h]
    · simp [delta,h,Ne.symm h]
  rw [he]
  rfl

theorem lower_pair (k q : ℕ) (v : List Term) :
    pairing (ket K v) (trans k q) = pairing (delta q) (lower k v) := by
  induction v with
  | nil => exact pairing_zero _
  | cons t ts ih =>
    change _ = pairing (delta q) (scale t.2 (down k t.1) ++ lower k ts)
    rw [ket_cons, pairing_add, pairing_times, ih, transpose, pairing_append, pairing_scale]

theorem highest_of_lower {k : ℕ} {v : List Term}
    (h : combine (lower k v) = []) : Highest k (ket K v) := by
  intro q
  rw [lower_pair, ← pairing_combine, h]
  rfl

theorem ket_support {v : List Term} {r : ℕ} (h : ket K v r ≠ 0) :
    ∃ t ∈ v, t.1 = r := by
  induction v with
  | nil => exact (h rfl).elim
  | cons t ts ih =>
    by_cases he : t.1 = r
    · exact ⟨t,List.mem_cons_self,he⟩
    obtain ⟨u,hu,hu'⟩ := ih (by
      simpa [ket_cons,delta,Ne.symm he] using h)
    exact ⟨u,List.mem_cons_of_mem _ hu,hu'⟩

end FQHEResearch.ChargedB09
