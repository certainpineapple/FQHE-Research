import FQHEResearch.ChargedB01PowerRowCoordinates

namespace FQHEResearch

/-- B.1: use an integer vacancy count to distinguish a higher-shell
quasiparticle from a genuine lower-shell hole. -/
def chargedB01PowerFlux (p N m : ℕ) : ℕ := p*(N-1)+m

def chargedB01PowerVacancy (N m : ℕ) : ℤ := 2*(m:ℤ)+4-(N:ℤ)

def chargedB01PowerClosedFlux (p n : ℕ) : ℕ := p*(2*n-1)+(n-2)

theorem chargedB01PowerShellCapacity (m : ℕ) :
    (m+1)+(m+3)=2*m+4 := by omega

theorem chargedB01PowerClosed_effectiveFlux (n m : ℕ) (hn : 2≤n) :
    (m+1)+(m+3)=2*n ↔ m=n-2 := by omega

theorem chargedB01PowerClosed_flux (p n : ℕ) (hn : 2≤n) :
    chargedB01PowerFlux p (2*n) (n-2)=chargedB01PowerClosedFlux p n ∧
    chargedB01PowerVacancy (2*n) (n-2)=0 := by
  constructor
  · rfl
  · unfold chargedB01PowerVacancy
    rw [Nat.cast_sub hn]
    push_cast
    omega

private theorem chargedB01PowerFlux_mul (p n : ℕ) (hn : 1≤n) :
    p*(2*n)=p*(2*n-1)+p := by
  calc
    p*(2*n) = p*((2*n-1)+1) := congrArg (fun t : ℕ => p*t) (by omega)
    _ = p*(2*n-1)+p := by rw [Nat.mul_add, mul_one]

/-- B.2 single quasihole: N=2n+1, m=n−1, one vacancy. -/
theorem chargedB01PowerQH_flux_vacancy (p n : ℕ) (hp : 1≤p) (hn : 2≤n) :
    chargedB01PowerFlux p (2*n+1) (n-1)=chargedB01PowerClosedFlux p n+p+1 ∧
    chargedB01PowerClosedFlux p n+p+1=(2*p+1)*n-1 ∧
    chargedB01PowerVacancy (2*n+1) (n-1)=1 := by
  have hmul := chargedB01PowerFlux_mul p n (by omega)
  unfold chargedB01PowerFlux chargedB01PowerClosedFlux chargedB01PowerVacancy
  rw [Nat.add_sub_cancel,hmul]
  have he : (2*p+1)*n=p*(2*n)+n := by ring
  rw [he,hmul]
  constructor
  · omega
  constructor
  · omega
  · rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast
    omega

/-- B.2 single quasiparticle: N=2n+1, m=n−2, one missing row
from the lowest two levels (signed vacancy −1). -/
theorem chargedB01PowerQP_flux_vacancy (p n : ℕ) (hp : 1≤p) (hn : 2≤n) :
    chargedB01PowerFlux p (2*n+1) (n-2)=chargedB01PowerClosedFlux p n+p ∧
    chargedB01PowerClosedFlux p n+p=(2*p+1)*n-2 ∧
    chargedB01PowerVacancy (2*n+1) (n-2)=(-1) := by
  have hmul := chargedB01PowerFlux_mul p n (by omega)
  unfold chargedB01PowerFlux chargedB01PowerClosedFlux chargedB01PowerVacancy
  rw [Nat.add_sub_cancel,hmul]
  have he : (2*p+1)*n=p*(2*n)+n := by ring
  rw [he,hmul]
  constructor
  · omega
  constructor
  · omega
  · rw [Nat.cast_sub hn]
    push_cast
    omega

/-- B.2 two quasiholes: N=2n, m=n−1, two vacancies. -/
theorem chargedB01PowerTwoQH_flux_vacancy (p n : ℕ) (hp : 1≤p) (hn : 2≤n) :
    chargedB01PowerFlux p (2*n) (n-1)=chargedB01PowerClosedFlux p n+1 ∧
    chargedB01PowerVacancy (2*n) (n-1)=2 := by
  unfold chargedB01PowerFlux chargedB01PowerClosedFlux chargedB01PowerVacancy
  constructor
  · omega
  · rw [Nat.cast_sub (by omega : 1≤n)]
    push_cast
    omega

/-- B.2 two quasiparticles: N=2n, m=n−3≥0 only for n≥3,
with signed vacancy −2 and one less physical flux. -/
theorem chargedB01PowerTwoQP_flux_vacancy (p n : ℕ) (hp : 1≤p) (hn : 3≤n) :
    chargedB01PowerFlux p (2*n) (n-3)=chargedB01PowerClosedFlux p n-1 ∧
    chargedB01PowerVacancy (2*n) (n-3)=(-2) := by
  unfold chargedB01PowerFlux chargedB01PowerClosedFlux chargedB01PowerVacancy
  constructor
  · omega
  · rw [Nat.cast_sub hn]
    push_cast
    omega

theorem chargedB01PowerFlux_add_particle (p N m : ℕ) (hN : 1≤N) :
    chargedB01PowerFlux p (N+1) m=chargedB01PowerFlux p N m+p := by
  unfold chargedB01PowerFlux
  rw [Nat.add_sub_cancel]
  have h : N=N-1+1 := by omega
  conv_lhs=>rw [h]
  rw [Nat.mul_add,mul_one]
  omega

/-- The common exchange scalar takes the expected values; p=1 is
the smallest odd/bosonic exponent. -/
theorem chargedB01PowerParity_even (k : ℕ) :
    (-1:ℂ)^(2*k+1)=(-1) := by
  rw [pow_succ,pow_mul]
  norm_num

theorem chargedB01PowerParity_odd (k : ℕ) :
    (-1:ℂ)^((2*k+1)+1)=1 := by
  have h : (2*k+1)+1=2*(k+1) := by omega
  rw [h,pow_mul]
  norm_num

end FQHEResearch
