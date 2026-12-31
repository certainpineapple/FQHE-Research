import FQHEResearch.ChargedB09Dual

/-! The sparse expansion preserves every linear coefficient probe. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K]

def cross (x : ℕ → K) (i j : ℕ) : K :=
  if i &&& j == 0 then
    if inversions i j == 0 then x (i+j) else -x (i+j)
  else 0

theorem wedge_term (x : ℕ → K) (a : Term) (b : List Term) :
    pairing x (wedge [a] b) = (a.2 : K) * pairing (cross x a.1) b := by
  induction b with
  | nil => simp [pairing, wedge]
  | cons t ts ih =>
    simp only [wedge, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
    rw [List.filterMap_cons, pairing, mul_add, ← ih]
    by_cases h : a.1 &&& t.1 == 0
    · by_cases hs : inversions a.1 t.1 == 0 <;>
        simp [h, hs, productTerm, cross, pairing, mul_add, mul_assoc]
    · simp [h, cross]

theorem wedge_left (x : ℕ → K) (a b : List Term) :
    pairing x (wedge a b) = pairing (fun i => pairing (cross x i) b) a := by
  induction a with
  | nil => rfl
  | cons t ts ih =>
    have he : wedge (t :: ts) b = wedge [t] b ++ wedge ts b := by simp [wedge]
    rw [he, pairing_append, wedge_term, ih, pairing]

theorem wedge_add (a b c : List Term) : wedge (a ++ b) c = wedge a c ++ wedge b c := by
  simp [wedge]

theorem contract_add (x : ℕ → K) (a b c : List Term) :
    pairing x (contract (a ++ b) c) = pairing x (contract a c) + pairing x (contract b c) := by
  simp only [contract, List.flatMap_append, pairing_combine, pairing_append]

theorem contract_left (x : ℕ → K) (a b : List Term) :
    pairing x (contract a b) =
    pairing (fun i => pairing (cross x i) (compatible (65535 - i % 65536) b)) a := by
  induction a with
  | nil => rw [contract, pairing_combine]; rfl
  | cons t ts ih =>
    have ht : ∀ n, lookup (fun j => compatible j b) n = compatible n b := by
      intro n
      cases n <;> rfl
    rw [show t :: ts = [t] ++ ts from rfl, contract_add, ih]
    simp only [contract, pairing_combine, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ht, wedge_term, List.singleton_append, pairing]

theorem contract_combine (x : ℕ → K) (a b : List Term) :
    pairing x (contract (combine a) b) = pairing x (contract a b) := by
  rw [contract_left, pairing_combine, contract_left]

theorem oneSide_eq (x : ℕ → K) (k : ℕ) (a b : Half) :
    pairing x (oneSide k a b) = pairing x (block k a b 1 0) := by
  cases a with
  | nil => rfl
  | cons e es => rw [block, minor, contract_combine]; rfl

end FQHEResearch.ChargedB09
