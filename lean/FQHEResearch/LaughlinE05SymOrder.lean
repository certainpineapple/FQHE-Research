import FQHEResearch.LaughlinE05Symmetric
import FQHEResearch.LaughlinE05Order

namespace FQHEResearch.LaughlinE05
noncomputable section

variable {ℓ a r p : ℕ}

theorem map_lower (a r ℓ : ℕ) :
    lower (symG a 1) (symG a r) r ℓ a ≤ Ideal.comap (incl a).toRingHom
      (lower (rows ℝ 1 a) (rows ℝ r a) r ℓ a) := by
  apply sup_le
  · apply tail_le.mpr
    intro j hj
    apply Ideal.mem_comap.mpr
    change incl a _ ∈ _
    rw [show incl a (symG a 1 j) = rows ℝ 1 a j from congrFun (symG_rows a 1) j]
    exact (le_sup_left : tail (rows ℝ 1 a) _ ≤ lower _ _ _ _ _) (mem_tail _ hj)
  · apply Ideal.span_le.mpr
    rintro _ ⟨k,q,hk,rfl⟩
    apply Ideal.mem_comap.mpr
    rw [funext (symG_one a)]
    change (incl a).toRingHom (exterior _ (fun j => PowerSeries.coeff _ j (symH a ^ r))
      r a k q) ∈ _
    rw [map_exterior,map_symH]
    have hm := mem_propagated (rows ℝ 1 a) (rows ℝ r a) r a q hk
    apply (le_sup_right : propagated _ _ _ _ _ ≤ lower _ _ _ _ _)
    have he : rows ℝ 1 a = fun j => PowerSeries.coeff _ j (complete MvPolynomial.X) := by
      funext j
      rw [rows,row,pow_one]
    rw [he] at hm ⊢
    exact hm

def Generated (r ℓ p : ℕ) := GeneratedThrough
    (A := fun a => Sym a) (fun a => symG a 1) (fun a => symG a r) r ℓ p

theorem symmetric_order (hr : 2 ≤ r) (hl : 2 ≤ ℓ) :
    Generated r ℓ p ↔ order r ℓ ≤ p := by
  constructor
  · intro hp
    apply order_le_generated ℝ hr hl
    intro a ha hw hpa
    apply tail_le.mpr
    intro j hj
    have h := map_lower a r ℓ (hp a ha hw hpa (mem_tail _ hj))
    rw [← show incl a (symG a r j) = rows ℝ r a j from congrFun (symG_rows a r) j]
    exact Ideal.mem_comap.mp h
  · intro hp a _ _ ha
    letI : Algebra ℚ (Sym a) := Algebra.compHom _ (algebraMap ℚ ℝ)
    exact above_order (symG_zero a 1) (symG_zero a r) hr hl (hp.trans_lt ha)

end
end FQHEResearch.LaughlinE05
