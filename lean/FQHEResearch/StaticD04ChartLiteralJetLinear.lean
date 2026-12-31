import FQHEResearch.StaticD04ChartExchangeParity
import FQHEResearch.StaticD04ChartGuidingMetric

/-! The literal jet is complex-linear on the guiding wave.
In particular the actual signed assignment jet is precisely the
chart signed sum, not just equal on individual orbital words. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {s : ℕ}

def literalJet (i j : Fin s) (b : Pattern s)
    (z : Fin s → ℂ) (k h : ℕ) : Wave s →ₗ[ℂ] ℂ where
  toFun F := ((series i j F b z).coeff k).coeff h
  map_add' F G := by
    have he : series i j (F+G) b z = series i j F b z + series i j G b z := by
      simp only [series,regular,leftBar,rightBar,Pi.add_apply,map_add,map_sub,
        mul_add,add_mul]
      ring
    change ((series i j (F+G) b z).coeff k).coeff h = _
    rw [he,Polynomial.coeff_add,Polynomial.coeff_add]
  map_smul' r F := by
    change ((series i j (r • F) b z).coeff k).coeff h =
      r*((series i j F b z).coeff k).coeff h
    have hF (c : Pattern s) : (r • F) c=C r * F c := by
      rw [Pi.smul_apply,← C_mul']
    have he : series i j (r • F) b z = Polynomial.C (Polynomial.C r) * series i j F b z := by
      simp only [series,regular,leftBar,rightBar,hF,pderiv_C_mul,map_add,map_sub,
        map_mul,atPair,eval₂Hom_C,RingHom.comp_apply]
      ring
    rw [he,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]

variable {ι : Type} [Fintype ι]

theorem literal_superpose_jet {i j : Fin s} (hne : i≠j) (u : ι → Word s)
    (x : ι → ℝ) (b : Pattern s) (z : Fin s → ℂ) (k h : ℕ) :
    literalJet i j b z k h (guidingSuperpose u x) =
      ∑ a,(x a:ℂ)*chartWordJet i j (u a) b z k h := by
  have he : guidingSuperpose u x = ∑ a,(x a:ℂ) • guidingWord (u a) := by
    funext c
    simp [guidingSuperpose,Finset.sum_apply,Pi.smul_apply]
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [map_smul]
  change (x a:ℂ)*((series i j (guidingWord (u a)) b z).coeff k).coeff h = _
  rw [chart_word_jet_literal hne]

end
end FQHEResearch.StaticD05.ChartBinding
