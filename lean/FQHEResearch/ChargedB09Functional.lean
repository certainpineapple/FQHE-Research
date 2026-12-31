import FQHEResearch.ChargedB09Dot

/-! A contact may involve several electronic coefficients, including
the three terms in the six-body functional. -/

namespace FQHEResearch.ChargedB09

abbrev Obs := List (ℤ × Probe)
abbrev Row := List Term
abbrev MatrixRows := List Row

def observe (f : Probe → Row) (g : Obs) : Row :=
  g.flatMap fun t => scale t.1 (f t.2)

def matrix (f : Probe → Row) (g : List Obs) := g.map (observe f)

def one (p : Probe) : Obs := [(1,p)]

theorem one_eq (f : Probe → Row) (p : Probe) : observe f (one p) = f p := by
  simp [one,observe,scale]

theorem contract_nil (a : Row) : contract a [] = [] := by
  unfold contract
  suffices h : (a.flatMap fun t => wedge [t]
      (lookup (fun x => compatible x []) (65535 - t.1 % 65536))) = [] by
    exact congrArg combine h
  simp [lookup_eq,compatible,wedge]

theorem single_nil {k : ℕ} {p : Probe}
    (ha : minor k p.1 0 = []) (hb : minor k p.2 0 = []) : single k p = [] := by
  rw [single, oneSide, oneSide, ha, hb, contract_nil, contract_nil]
  rfl

def accepts {K : Type*} [CommRing K] (T : MatrixRows) (x : ℕ → K) :=
  ∀ r ∈ T, pairing (liftRows x) r = 0

def residual (T : MatrixRows) (v : Row) :=
  T.all (fun r => dot r v == 0)

theorem accepts_of {K : Type*} [CommRing K] {T : MatrixRows} {v : Row}
    (h : residual T v = true) : accepts T (ket K v) := by
  intro r hr
  have hz : dot r v = 0 := eq_of_beq (List.all_eq_true.mp h r hr)
  rw [← dot_eq,hz, Int.cast_zero]

theorem observe_single (f : Probe → Row) (g : List Probe) :
    matrix f (g.map one) = g.map f := by simp [matrix,Function.comp_def,one_eq]

end FQHEResearch.ChargedB09
