import FQHEResearch.ChargedF05DeletedOmegaFactor
import FQHEResearch.ChargedF05DoubleMarkerImage

/-! Literal normalized two-pair table for the deleted witness.
Every exponent is accounted for, including the even center gap
and the common integer multiplicity. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n p : ℕ}

def deletedTailTable (n p : ℕ) (x : ℂ) (q : Chart 2 0) : V (n+1) :=
  C (deletedMultiplicity n : ℂ) *
    C ((q.w 0-x)^(2*p)*(q.w 1-x)^(2*p)) *
      pinned (n+1) x^(p+1)

theorem deletedTailTable_flip (n p : ℕ) (x : ℂ) (q : Chart 2 0) :
    deletedTailTable n p x (flip q) = deletedTailTable n p x q := by
  simp only [deletedTailTable,flip_zero,flip_one,mul_comm ((q.w 1-x)^(2*p))]

theorem deleted_twoRead (hp : 1 ≤ p) (x : ℂ) (q : Chart 2 0) :
    twoRead (n:=n) p (q.w 0) (q.w 1) (deletedOmega n p x) =
      ((p-1).factorial:ℂ)^2 •
      (doubleAmp p n q * (base p (n+1) *
        (C ((q.w 1-q.w 0)^(2*(n+1))) * deletedTailTable n p x q))) := by
  let d : V (n+1) := C (q.w 1-q.w 0)
  let a : V (n+1) := C (q.w 0-x)
  let b : V (n+1) := C (q.w 1-x)
  let L := pinned (n+1) x
  let U := pinned (n+1) (q.w 0)
  let V' := pinned (n+1) (q.w 1)
  let D : V (n+1) := chargedVandermonde
  have hg (c : V (n+1)) :
      c^(4*(p-1))*c^2*c^(2*(n+3)) = c^(4*p+2)*c^(2*(n+1)) := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1 <;> omega
  have ha (c : V (n+1)) : (c^2)^(p-1)*c^2=c^(2*p) := by
    rw [← pow_mul,← pow_add]
    congr 1 <;> omega
  have hw (c : V (n+1)) : c^(2*(p-1))*c^2=c^(2*p) := by
    rw [← pow_add]
    congr 1 <;> omega
  have hf (c : V (n+1)) : c^(p-1)*c^2=c^(p+1) := by
    rw [← pow_add]
    congr 1 <;> omega
  rw [deletedOmega_factor,read_two,deletedQuotient_read,deleted_symSeed_read,distinctRead_delta]
  simp only [twoInput,cross,doubleAmp,amp,base,wall_two,deletedTailTable,
    smul_eq_C_mul,map_mul,map_pow,mul_pow]
  calc
    _ = C (((p-1).factorial:ℂ)^2) * C (deletedMultiplicity n : ℂ) *
        (d^(4*(p-1))*d^2*d^(2*(n+3))) *
        ((a^2)^(p-1)*a^2) * ((b^2)^(p-1)*b^2) *
        (U^(2*(p-1))*U^2) * (V'^(2*(p-1))*V'^2) *
        (L^(p-1)*L^2) * (D^(p-1)*D^2) := by
      dsimp only [d,a,b,L,U,V',D]
      simp only [map_pow]
      ring
    _ = _ := by
      rw [hg d,ha a,ha b,hw U,hw V',hf L,hf D]
      dsimp only [d,a,b,L,U,V',D]
      simp only [map_pow]
      ring

end FQHEResearch.OrbitalWindow.Mark
