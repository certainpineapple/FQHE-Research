import FQHEResearch.ChargedB09Exterior

/-! Remove collection of identical keys from both halves of the exact
Laplace readout, on every linear coefficient test, without changing
the high-row count or complement filter. -/
namespace FQHEResearch.ChargedB09
variable {K : Type*} [CommRing K]

def rawMinor (k : ℕ) : List ℕ → ℕ → List Term
  | [], h => if h == 0 then [(0,1)] else []
  | e :: es, h =>
    wedge (rawMinor k es h) (column k e false) ++
      if h == 0 then [] else wedge (rawMinor k es (h-1)) (column k e true)

theorem minor_uncompressed (k : ℕ) (es : List ℕ) (h : ℕ) (x : ℕ → K) :
    pairing x (minor k es h) = pairing x (rawMinor k es h) := by
  induction es generalizing h x with
  | nil => rfl
  | cons e es ih =>
    rw [minor,rawMinor,pairing_combine,pairing_append,pairing_append]
    congr 1
    · rw [wedge_left,wedge_left,ih]
    · by_cases hh : h == 0
      · simp [hh]
      · simp only [if_neg hh]
        rw [wedge_left,wedge_left,ih]

theorem pairing_compatible (x : ℕ → K) (a : ℕ) (b : List Term) :
    pairing x (compatible a b) =
      pairing (fun i => if i % 65536 == a then x i else 0) b := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    unfold compatible at *
    by_cases h : t.1 % 65536 == a
    · simp [List.filter_cons,h,pairing,ih]
    · simp [List.filter_cons,h,pairing,ih]

theorem contract_pairing_congr {a a' b b' : List Term}
    (ha : ∀ x : ℕ → K, pairing x a = pairing x a')
    (hb : ∀ x : ℕ → K, pairing x b = pairing x b') (x : ℕ → K) :
    pairing x (contract a b) = pairing x (contract a' b') := by
  rw [contract_left,contract_left,ha]
  have he :
      (fun i => pairing (cross x i) (compatible (65535-i%65536) b)) =
      (fun i => pairing (cross x i) (compatible (65535-i%65536) b')) := by
    funext i
    rw [pairing_compatible,pairing_compatible,hb]
  rw [he]

theorem block_uncompressed (k : ℕ) (a b : List ℕ) (i j : ℕ) (x : ℕ → K) :
    pairing x (block k a b i j) =
      pairing x (contract (rawMinor k a i) (rawMinor k b j)) := by
  unfold block
  exact contract_pairing_congr (minor_uncompressed k a i) (minor_uncompressed k b j) x

end FQHEResearch.ChargedB09
