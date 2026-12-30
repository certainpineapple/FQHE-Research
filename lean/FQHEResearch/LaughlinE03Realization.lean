import FQHEResearch.LaughlinE03Kernel

/-! Realization of the power-series determinant as a product functional
on the actual cubic Vandermonde. The first b arguments are high orbitals. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

def window (s a b m : ℕ) (i : Fin (s+1)) : Test (PowerSeries (Q s m)) :=
  if i.val < b then
    testMul (high (2*s) (liftZ s m * liftZ s m)) (Polynomial.X^i.val)
  else testMul (low m (gen (Q s m) s a)) (Polynomial.X^(i.val-b))

theorem nat_unit {A : Type*} [CommRing A] [Algebra ℂ A] {k : ℕ} (hk : 0 < k) :
    IsUnit (k : PowerSeries A) := by
  have h : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne')
  simpa using (h.map (algebraMap ℂ A)).map (PowerSeries.C A)

theorem testMul_eq {S L : Test R} {B : Polynomial R} (h : ∀ p, S (B*p) = L p)
    (q : Polynomial R) : testMul L q = testMul S (q*B) := by
  apply LinearMap.ext
  intro p
  change L (q*p) = S (q*B*p)
  rw [mul_comm q B, mul_assoc, h]

theorem realization {s a b m : ℕ} (hs : s+1 = a+b) (hm : m+b = 2*s)
    (ha : a ≤ b) :
    (grid s a m).det = -((basisSign s : ℤ) : PowerSeries (Q s m)) *
      moment (window s a b m) (delta (s+1) (PowerSeries (Q s m)) ^ 3) := by
  letI : Nontrivial (Q s m) := quotient_nontrivial (by omega)
  obtain ⟨B₀,hB₀,he₀⟩ := square_factor hm
  let B := B₀.map (PowerSeries.C _)
  let G := gen (Q s m) s a
  let Z := liftZ s m
  have he : Z * Z = X^m * B := by
    unfold Z liftZ B
    rw [← Polynomial.map_mul, he₀, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have hB : Full b B := hB₀.map _
  have hc : IsCoprime B G := res_coprime (n := s+1) (by omega) hB (gen_deg s a)
    (by omega) (res_unit hB (gen_specialize (by omega) a) _)
  obtain ⟨S,hL,hH⟩ := glue (full_lift s m).square hB (gen_0 s a) hm.symm he hc
  have ht : window s a b m = fun i : Fin (s+1) => testMul S (syl b B G i.val) := by
    funext i
    rw [window, syl]
    split
    · exact testMul_eq hH _
    · exact testMul_eq hL _
  rw [grid_mixed, ht]
  exact basisMoment hs hm ha (full_lift s m) hB (gen_deg s a) (gen_0 s a)
    he S hH hL (nat_unit Fintype.card_pos)

end FQHEResearch.LaughlinE03