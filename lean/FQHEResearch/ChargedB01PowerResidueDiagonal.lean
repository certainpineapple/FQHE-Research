import FQHEResearch.ChargedB01PowerResidueGlobalShift
import FQHEResearch.ChargedResidueDiagonalShift

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerCrossList_diag_shift {n : ℕ} (power : ℕ) (κ c₀ w : ℂ) (e : ℕ)
    (W N W' N' : Polynomial ℂ) (ε : Fin (n+1)→Fin 2)
    (hLocal : ∀ i b (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ),
      chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N i b (chargedPowerDoubleCross power i w*H))=
        chargedSlotPower i w e*chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W' N' i b H))
    (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows κ c₀ W N ε l (chargedPowerCrossList power w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^e)*
        MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedPowerResidueRows κ c₀ W' N' ε l H) := by
  have he := congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1)))
    (chargedPowerResidueRows_global_shift power κ c₀ w e W N W' N' ε hLocal l hn H)
  simpa only [map_mul,chargedCollapseRows_diag,chargedPowerList_diag w e l hn] using he

theorem chargedPowerCrossList_diag_existing {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ) (W0 N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows κ c₀ ((X-C w)*W0) N ε l (chargedPowerCrossList power w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(power+1))*
        MvPolynomial.rename (chargedDoubleDiag (n+1))
          (chargedPowerResidueRows κ c₀ ((X-C w)*W0) (N+C ((power:ℂ)-c₀)*W0) ε l H) := by
  apply chargedPowerCrossList_diag_shift power κ c₀ w (power+1) ((X-C w)*W0) N ((X-C w)*W0) (N+C ((power:ℂ)-c₀)*W0) ε
  · intro i b P
    exact chargedPowerResidueLocalRow_shift_existing power hp κ c₀ w W0 N i b P
  · exact hn

theorem chargedPowerCrossList_diag_fresh {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows κ c₀ W N ε l (chargedPowerCrossList power w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^power)*
        MvPolynomial.rename (chargedDoubleDiag (n+1))
          (chargedPowerResidueRows κ c₀ ((X-C w)*W) ((X-C w)*N+C ((power:ℂ)-c₀)*W) ε l H) := by
  apply chargedPowerCrossList_diag_shift power κ c₀ w power W N ((X-C w)*W) ((X-C w)*N+C ((power:ℂ)-c₀)*W) ε
  · intro i b P
    exact chargedPowerResidueLocalRow_shift_fresh power hp κ c₀ w W N i b P
  · exact hn

end FQHEResearch
