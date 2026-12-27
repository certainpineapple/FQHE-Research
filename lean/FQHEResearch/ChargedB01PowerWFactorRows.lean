import FQHEResearch.ChargedB01PowerRowMixture

namespace FQHEResearch
open Polynomial

noncomputable def chargedPowerWRowsApply {d q : ℕ} (κ c : ℂ) (W : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) :
    List (Fin (q+1))→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | [],H=>H
  | i::l,H=>chargedPowerRowFG κ c i (W*chargedBasisF (r i)) (W*chargedBasisG (r i))
      (chargedPowerWRowsApply κ c W r l H)

noncomputable def chargedPowerClearedRowsApply {d q : ℕ} (κ c : ℂ) (W N : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) :
    List (Fin (q+1))→MvPolynomial (Fin (q+1)) ℂ→MvPolynomial (Fin (q+1)) ℂ
  | [],H=>H
  | i::l,H=>chargedPowerClearedRow κ c i W N (chargedBasisF (r i)) (chargedBasisG (r i))
      (chargedPowerClearedRowsApply κ c W N r l H)

theorem chargedPowerWRowsApply_cross {d q : ℕ} (p : ℕ) (hp : 1≤p)
    (κ c : ℂ) (W : ℂ[X]) (r : Fin (q+1)→Fin 2 × Fin d)
    (l : List (Fin (q+1))) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerWRowsApply κ c W r l (chargedPowerWCross p W*H)=
      chargedPowerWCross p W*chargedPowerClearedRowsApply κ c W (C (2*(p:ℂ)-c)*W.derivative) r l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [chargedPowerWRowsApply,chargedPowerClearedRowsApply,ih,chargedPowerRowFG,
      chargedPowerRow_W_cross p hp κ c]

/-- The cleared ordered physical rows are additive and linear in
the input, so they can be regrouped exactly in the quotient bridge. -/
theorem chargedPowerClearedRow_add {q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (W N F G : ℂ[X]) (H K : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerClearedRow κ c i W N F G (H+K)=
      chargedPowerClearedRow κ c i W N F G H+chargedPowerClearedRow κ c i W N F G K := by
  simp only [chargedPowerClearedRow,chargedPartial_add]
  ring

theorem chargedPowerClearedRow_Cmul {q : ℕ} (κ c z : ℂ) (i : Fin (q+1))
    (W N F G : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerClearedRow κ c i W N F G (MvPolynomial.C z*H)=
      MvPolynomial.C z*chargedPowerClearedRow κ c i W N F G H := by
  simp only [chargedPowerClearedRow,chargedPartial_mul,chargedPartial_C,zero_mul,zero_add]
  ring

end FQHEResearch
