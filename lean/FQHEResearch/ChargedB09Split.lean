import FQHEResearch.ChargedB09Exterior

/-! Verify a large four-column expansion in independent batches.
All partitions are checked by concatenation before contraction. -/

namespace FQHEResearch.ChargedB09

abbrev Batch := List (List Term)

def pieces (c b : List Term) (a : Batch) :=
  a.flatMap fun t => contract (wedge t c) b

variable {K : Type*} [CommRing K]

theorem pieces_eq (x : ℕ → K) (a : Batch) (c b : List Term) :
    pairing x (contract (wedge a.flatten c) b) = pairing x (pieces c b a) := by
  induction a with
  | nil => rw [contract, pairing_combine]; rfl
  | cons t ts ih =>
    rw [List.flatten_cons, wedge_add, contract_add, ih]
    exact (pairing_append x _ _).symm

def finalPart (k h e : ℕ) (es b : Half) :=
  contract (wedge (minor k es (h-1)) (column k e true)) (minor k b 0)

theorem partial_eq (x : ℕ → K) (k h e : ℕ) (es b : Half) (hh : h ≠ 0)
    (a : Batch) (ha : minor k es h = a.flatten) :
    pairing x (contract (lastColumn k (e :: es) h) (minor k b 0)) =
      pairing x (pieces (column k e false) (minor k b 0) a ++ finalPart k h e es b) := by
  rw [lastColumn, if_neg (by simpa using hh : ¬ (h == 0) = true), ha, contract_add,
    pieces_eq, pairing_append]
  rfl

def joined (b : List Term) (a : Batch) := a.flatMap fun t => contract t b

theorem joined_eq (x : ℕ → K) (a : Batch) (b : List Term) :
    pairing x (contract a.flatten b) = pairing x (joined b a) := by
  induction a with
  | nil => rw [contract, pairing_combine]; rfl
  | cons t ts ih =>
    rw [List.flatten_cons, contract_add, ih]
    exact (pairing_append x _ _).symm

end FQHEResearch.ChargedB09
