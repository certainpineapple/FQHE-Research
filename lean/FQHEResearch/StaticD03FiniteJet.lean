import FQHEResearch.StaticD03Magnetic
import FQHEResearch.StaticD03Positive

/-! Full sphere matrix in a common chart selected by the pair momentum.
Each single orbital uses its closer pole for its normalization. Moving
a monomial to the other chart replaces both exponents by complements
and adjusts the power of √N. The two charts differ in their tangent
orientation by a common sign, irrelevant to each squared jet. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart StaticD01 Filter
noncomputable section

def turn (N : ℕ) (a : Powers) : Powers := ⟨N+1-a.z,1-a.bar⟩

def changeScale (N : ℕ) (a : Powers) :=
  (Real.sqrt N)^(a.z+a.bar) / (Real.sqrt N)^((turn N a).z+(turn N a).bar)

def profileOf (N : ℕ) (q : Bool) (x : Orb) (b : Bool) : Powers :=
  let a := powers (localOrb N x) b
  if left N x = q then a else turn N a

def coefficient (N : ℕ) (q : Bool) (x : Orb) (b : Bool) :=
  let o := localOrb N x
  coeff o b (1/N) * if left N x = q then 1 else changeScale N (powers o b)

def mono (N : ℕ) (q : Bool) (x : Chart.Pair) (b : Side) : Product :=
  ⟨profileOf N q x.1 b.1, profileOf N q x.2 b.2⟩

def factor (N : ℕ) (q : Bool) (x : Chart.Pair) (b : Side) :=
  coefficient N q x.1 b.1 * coefficient N q x.2 b.2

/-- Fourier decomposition of the D.1 integral. The radial variable
is the squared spinor component in the selected chart. -/
def measure (N : ℕ) (u v : Powers) :=
  (N:ℝ) * gram N u v * if charge u = charge v then 1 else 0

abbrev Split (k h : ℕ) := Fin (k+1) × Fin (h+1)

def profileJet (k h : ℕ) (u : Product) (i : Split k h) :=
  exponent u k h i.1.val i.2.val

def pieceJet (N k h : ℕ) (u : Product) (i : Split k h) :=
  jet u k h i.1.val i.2.val (1/N)

def orderedJet (N k h : ℕ) (u v : Product) :=
  ∑ i : Split k h, ∑ j : Split k h, pieceJet N k h u i * pieceJet N k h v j *
    measure N (profileJet k h u i) (profileJet k h v j)

def matrix (p N : ℕ) (q : Bool) (x y : Chart.Pair) :=
  weight p (1/N) * ∑ a : Side, ∑ b : Side, factor N q x a * factor N q y b *
    ∑ o : Order p, orderedJet N o.val.1.val o.val.2.val (mono N q x a) (mono N q y b)

def axis (N m : ℕ) : Bool := decide (m ≤ N+2)

def physical (p N : ℕ) (x y : Chart.Pair) :=
  if momentum x = momentum y then matrix p N (axis N (momentum x)) x y else 0

theorem measure_psd (N : ℕ) : PSD (measure N) := by
  have h : PSD (gram N) := fun _ _ u => gram_nonneg N u
  exact (h.scale (Nat.cast_nonneg N)).gate charge (fun _ => 1) (fun _ => one_pos.le)

theorem jet_psd (N k h : ℕ) : PSD (orderedJet N k h) :=
  (measure_psd N).combine (profileJet k h) (pieceJet N k h)

theorem matrix_psd (p N : ℕ) (q : Bool) (hw : 0 ≤ weight p (1/N)) :
    PSD (matrix p N q) := by
  have he := PSD.sum (fun o : Order p => orderedJet N o.val.1.val o.val.2.val)
    (fun _ => jet_psd _ _ _)
  exact (he.combine (mono N q) (factor N q)).scale hw

theorem physical_psd (p N : ℕ) (hw : 0 ≤ weight p (1/N)) :
    PSD (physical p N) :=
  PSD.splice (fun m => matrix p N (axis N m)) (fun _ => matrix_psd p N _ hw) momentum

end
end FQHEResearch.StaticD03.Sphere