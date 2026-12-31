import FQHEResearch.StaticD05IntegralDecay

/-! A single definition of the D.14 block and Rayleigh diameter at
arbitrary particle number. Only subsets of size at least two contribute. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD01 MvPolynomial MeasureTheory Filter
noncomputable section

abbrev Labels (n : ℕ) := Finset (Fin n)

def subsets (n : ℕ) : Finset (Labels n) :=
  (Finset.univ : Labels n).powerset.filter fun I => 2 ≤ I.card

variable {n : ℕ}

def sign (I : Labels n) : ℤ := (-1)^(n-I.card)

def restricted (p : ℕ) (I : Labels n) (F : Wave n) :=
  ∑ i ∈ I, ∑ j ∈ I, if i < j then contact i j p F else 0

def eliminated (p M : ℕ) (x : P n) (I : Labels n) :=
  minimum (restricted p I) (Lifts M x)

def connected (p M : ℕ) (x : P n) :=
  ∑ I ∈ subsets n, (sign I : ℝ) * eliminated p M x I

def size (x : P n) :=
  ∫ u : Sample n, ‖eval (fun i => Four.sample (u i)) x‖^2 ∂sphere n

def units (n p M : ℕ) : Set (P n) :=
  {x | Relative n M x ∧ Physical p x ∧ size x = 1}

def width (n p M : ℕ) := diameter (units n p M) (connected p M)

def persistent (p n : ℕ) := ¬ Tendsto (width n p) atTop (nhds 0)

def firstOrder (p : ℕ) := if p ≤ 2 then 5 else 4

theorem eliminated_pair (p M : ℕ) (x : P n) {i j : Fin n} (h : i < j) :
    eliminated p M x {i,j} = onePair i j p M x := by
  apply Four.minimum_congr
  intro F _
  simp [restricted,h.ne,h,not_lt.mpr h.le]

theorem two (p M : ℕ) (x : P 2) : connected p M x = onePair 0 1 p M x := by
  have h : subsets 2 = {{0,1}} := by decide
  rw [connected,h,Finset.sum_singleton,eliminated_pair p M x (i := 0) (j := 1) (by decide),
    show sign ({0,1} : Labels 2) = 1 by decide,Int.cast_one,one_mul]

theorem triple (p M : ℕ) (x : P 3) : eliminated p M x {0,1,2} = trimer p M x := by
  apply Four.minimum_congr
  intro F _
  simp (config := { decide := true }) [restricted,Finset.sum_insert,Fin.sum_univ_three,tripleEdge,edge]

theorem three (p M : ℕ) (x : P 3) : connected p M x = connectedThree p M x := by
  have h : subsets 3 = {{0,1,2},{0,1},{0,2},{1,2}} := by decide
  rw [connected,h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton,triple,
    eliminated_pair p M x (i := 0) (j := 1) (by decide),
    eliminated_pair p M x (i := 0) (j := 2) (by decide),
    eliminated_pair p M x (i := 1) (j := 2) (by decide)]
  simp (config := { decide := true }) [sign,Finset.card_insert_of_not_mem,connectedThree,Fin.sum_univ_three,edge]
  ring

end
end FQHEResearch.StaticD05.Sector
