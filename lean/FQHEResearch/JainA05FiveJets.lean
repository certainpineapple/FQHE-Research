import FQHEResearch.JainA05FiveBlocks

/-! Paper I, §10. Evaluate the third column of the two three-row
blocks. The product rule for the actual last input gives the
factor β = 2p−c without dividing by a polynomial. -/

open MvPolynomial
namespace FQHEResearch.JainA05FiveJets
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05PairJet
open FQHEResearch.JainA05DoublePair
open FQHEResearch.JainA05FiveBlocks

noncomputable def W (u v : ℂ) : P 0 := (X 0-C u)*(X 0-C v)
noncomputable def W' (u v : ℂ) : P 0 := 2*X 0-C u-C v

theorem derivative_W (u v : ℂ) : chargedPartial 0 (W u v) = W' u v := by
  simp [W,W',chargedPartial_mul,chargedPartial_sub,chargedPartial_X,chargedPartial_C]
  ring

theorem derivative_last (p : ℕ) (u v : ℂ) :
    W u v * chargedPartial 0 (lastInput p u v) =
      C (2*(p:ℂ)) * W' u v * lastInput p u v := by
  have he : lastInput p u v = C ((v-u)^(4*p)) * W u v ^ (2*p) := last_input _ _ _
  simp only [he,chargedPartial_mul,chargedPartial_C,zero_mul,zero_add,chargedB01Partial_pow,
    derivative_W,map_mul,map_ofNat,map_natCast]
  cases p with
  | zero => simp
  | succ p =>
    rw [show 2*(p+1) = (2*p+1)+1 by omega,Nat.add_sub_cancel,pow_succ _ (2*p+1)]
    push_cast
    ring

theorem E_apply (f : Polynomial ℂ) (H : P 0) :
    localRow (E f) 0 H = chargedLiftRow 0 f * H := by
  simp [localRow_apply,E,chargedRowAt,chargedLiftRow]

theorem D_apply (p : ℕ) (g : Polynomial ℂ) (H : P 0) :
    localRow (D p g) 0 H =
      -C (c p) * chargedLiftRow 0 g.derivative * H + chargedLiftRow 0 g * chargedPartial 0 H := by
  simp [localRow_apply,D,chargedRowAt,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_neg]

theorem e_major (p i j : ℕ) (u v : ℂ) :
    ((jetMatrix p u v (eRows p i j)).submatrix
      (eOrder ∘ Sum.inl) (eOrder ∘ Sum.inl)).det =
      C (v-u)*W u v*lastInput p u v := by
  rw [Matrix.det_fin_three]
  simp [jetMatrix,eRows,eOrder,E_apply,chargedLiftRow,Polynomial.eval₂_pow,W]
  ring

theorem d_major_raw (p i j : ℕ) (u v : ℂ) :
    ((jetMatrix p u v (dRows p i j)).submatrix
      (dOrder ∘ Sum.inl) (dOrder ∘ Sum.inl)).det =
      C (v-u) * (W u v * chargedPartial 0 (lastInput p u v) -
        C (c p) * W' u v * lastInput p u v) := by
  rw [Matrix.det_fin_three]
  simp [jetMatrix,dRows,dOrder,D_apply,chargedLiftRow,Polynomial.eval₂_pow,
    Polynomial.derivative_X_pow,Polynomial.eval₂_mul,W,W']
  ring

theorem d_major (p i j : ℕ) (u v : ℂ) :
    ((jetMatrix p u v (dRows p i j)).submatrix
      (dOrder ∘ Sum.inl) (dOrder ∘ Sum.inl)).det =
    C (v-u)*C (beta p)*W' u v*lastInput p u v := by
  rw [d_major_raw,derivative_last,beta]
  simp only [map_sub]
  ring

theorem det_E (p i j : ℕ) (u v : ℂ) :
    (jetMatrix p u v (eRows p i j)).det =
      C (v-u)*W u v*lastInput p u v*C (u^i*v^j-v^i*u^j) := by
  rw [block_det _ eOrder (e_zero _ _ _ _ _),e_minor,e_major]

theorem det_D (p i j : ℕ) (u v : ℂ) :
    (jetMatrix p u v (dRows p i j)).det =
      C (v-u)*C (beta p)*W' u v*lastInput p u v*C (u^i*v^j-v^i*u^j) := by
  rw [block_det _ dOrder (d_zero _ _ _ _ _),d_minor,d_major]

end FQHEResearch.JainA05FiveJets
