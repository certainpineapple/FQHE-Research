import FQHEResearch.ChargedB09Rows

/-! Combine equal exterior monomials between stages of the four-column
Laplace expansion. Correctness will not require the lists to be sorted. -/

namespace FQHEResearch.ChargedB09

def mergeAux : ℕ → List Term → List Term → List Term
  | 0, a, b => a ++ b
  | _+1, [], bs => bs
  | _+1, a :: as, [] => a :: as
  | n+1, a :: as, b :: bs =>
    if a.1 < b.1 then a :: mergeAux n as (b :: bs)
    else if b.1 < a.1 then b :: mergeAux n (a :: as) bs
    else if a.2 + b.2 == 0 then mergeAux n as bs
    else (a.1, a.2 + b.2) :: mergeAux n as bs

def merge := mergeAux 16384

def pairwise : List (List Term) → List (List Term)
  | a :: b :: t => merge a b :: pairwise t
  | t => t

def reduce : ℕ → List (List Term) → List Term
  | 0, t => t.flatten
  | n+1, t => reduce n (pairwise t)

def combine (l : List Term) := reduce 16 (l.map (fun a => [a]))

def minor (k : ℕ) : List ℕ → ℕ → List Term
  | [], h => if h == 0 then [(0,1)] else []
  | e :: es, h =>
    let a := wedge (minor k es h) (column k e false)
    let b := if h == 0 then [] else wedge (minor k es (h-1)) (column k e true)
    combine (a ++ b)

def compatible (a : ℕ) (b : List Term) : List Term :=
  b.filter (fun u => u.1 % 65536 == a)

def lookup {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | j+1 => f (j+1)

def contract (a b : List Term) : List Term :=
  let entriesAt := lookup fun x => compatible x b
  combine (a.flatMap fun t => wedge [t] (entriesAt (65535 - t.1 % 65536)))

/-- Both lists are in reverse order of evaluation. In the second
list this also reverses four columns, an even permutation. -/
def block (k : ℕ) (a b : List ℕ) (i j : ℕ) :=
  contract (minor k a i) (minor k b j)

def readout (k h : ℕ) (a b : List ℕ) :=
  ((List.range (h+1)).flatMap fun i => block k a b i (h-i))

end FQHEResearch.ChargedB09
