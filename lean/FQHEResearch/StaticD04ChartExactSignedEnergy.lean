import FQHEResearch.StaticD04ChartSuperposedOrderEnergy
import FQHEResearch.StaticD04ChartGuidingNormalized
import FQHEResearch.StaticD03Expand

/-! Exact original local chart matrix on the physical guiding state,
all p, including the parity-restricted contact and factorial metric.
The contact factor 1/2 cancels the repeated-centre Gaussian factor 2. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD01 MeasureTheory
noncomputable section
variable {s : ℕ} {ι : Type} [Fintype ι]

theorem labelled_order_sum (e : StaticD01.Pair s) (p : ℕ) (w v : Word s) :
    planeWeight p * ∑ o : Order p,labelledOrder e w v o.val.1.val o.val.2.val =
      StaticD03.Chart.contact p (extract w e) (extract v e) 0 *
        ∏ r,spectator w v e r 0 := by
  unfold labelledOrder StaticD03.Chart.contact
  rw [weight_zero]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _=>?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _=>?_
  exact Finset.sum_congr rfl fun o _=>by ring

theorem unfiltered_pair_exact (e : StaticD01.Pair s) (p : ℕ)
    (u : ι → Word s) (x : ι → ℝ) :
    unfilteredContact e.val.1 e.val.2 p (guidingSuperpose u x) =
      quad (fun w v=>StaticD03.Chart.contact p (extract w e) (extract v e) 0 *
        ∏ r,spectator w v e r 0) u x := by
  unfold unfilteredContact
  rw [Finset.sum_comm]
  simp only [superposed_order_energy,← Finset.mul_sum]
  rw [show planeWeight p/2*(2*∑ o : Order p,
      quad (fun w v=>labelledOrder e w v o.val.1.val o.val.2.val) u x) =
      planeWeight p*∑ o : Order p,
        quad (fun w v=>labelledOrder e w v o.val.1.val o.val.2.val) u x by ring]
  rw [← quad_sum,← quad_scale]
  exact congrArg (fun K=>quad K u x) (funext fun w=>funext fun v=>labelled_order_sum e p w v)

theorem signed_literal_jet {i j : Fin s} (hne : i≠j) (p : ℕ)
    (u : ι → Word s) (x : ι → ℝ) (b : Pattern s) (z : Fin s → ℂ) (k h : ℕ) :
    literalJet i j b z k h (guidingSigned p u x) =
      signedChartJet p u x i j b z k h := by
  unfold guidingSigned signedChartJet
  rw [literal_superpose_jet hne,Fintype.sum_prod_type]
  rfl

theorem signed_contact_filter {i j : Fin s} (hne : i≠j) (l : ℕ)
    (u : ι → Word s) (x : ι → ℝ) :
    StaticD05.contact i j (l+1) (guidingSigned (l+1) u x) =
      unfilteredContact i j (l+1) (guidingSigned (l+1) u x) := by
  unfold StaticD05.contact unfilteredContact
  congr 1
  refine Finset.sum_congr rfl fun b _=>?_
  refine Finset.sum_congr rfl fun o _=>?_
  by_cases hb : b i=false ∧ b j=false
  · by_cases hp : (o.val.1.val+o.val.2.val+1)%2=(l+1)%2
    · simp [hb,hp,StaticD01.Plane.coeffAt,literalJet]
    · have hz (z : Sample s) :
        literalJet i j b (gaussian i z) o.val.1.val o.val.2.val
          (guidingSigned (l+1) u x)=0 := by
        rw [signed_literal_jet hne]
        exact signed_chart_jet_forbidden hne l u x b _ _ _ hp
      simp [hb,hp,hz]
  · rw [if_neg (fun he=>hb ⟨he.1,he.2.1⟩),if_neg hb]

theorem actual_contact_scale (i j : Fin s) (p : ℕ) (c : ℂ) (F : Wave s) :
    StaticD05.contact i j p (c • F) = ‖c‖^2 * StaticD05.contact i j p F := by
  unfold StaticD05.contact
  rw [mul_left_comm (‖c‖^2) (planeWeight p/2)]
  apply congrArg (fun z : ℝ => (planeWeight p/2)*z)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _=>?_
  split_ifs with H
  · change (∫ z, ‖literalJet i j b (gaussian i z) o.val.1.val o.val.2.val (c • F)‖^2
      ∂sphere s) = _
    simp only [map_smul,norm_smul,mul_pow,smul_eq_mul,norm_mul,integral_const_mul]
    <;> rfl
  · simp

theorem exact_signed_chart_energy (l : ℕ) (u : ι → Word s) (x : ι → ℝ) :
    (∑ e : StaticD01.Pair s,
      StaticD05.contact e.val.1 e.val.2 (l+1) (normalizedGuiding (l+1) u x)) =
      energy (l+1) u 0 x := by
  have hn : 0 < (s.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : ‖(1/(Real.sqrt (s.factorial:ℝ):ℂ))‖^2=1/(s.factorial:ℝ) := by
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt hn.le]
  have he (e : StaticD01.Pair s) :
      StaticD05.contact e.val.1 e.val.2 (l+1) (normalizedGuiding (l+1) u x)=
      (1/(s.factorial:ℝ))*quad (fun w v=>StaticD03.Chart.contact (l+1)
        (extract w e) (extract v e) 0 * ∏ r,spectator w v e r 0)
        (assign u) (signed s (l+1) x) := by
    rw [normalizedGuiding,actual_contact_scale,hs,signed_contact_filter (ne_of_lt e.property),
      guidingSigned,unfiltered_pair_exact e]
  simp only [he]
  rw [← Finset.mul_sum,← quad_sum]
  change (1/(s.factorial:ℝ))*quad (fun w v=>labelled (l+1) w v 0)
      (assign u) (signed s (l+1) x) = _
  change _ = quad (fun w v=>entry (l+1) w v 0) u x
  simp only [entry,← inv_mul_eq_div]
  rw [quad_scale,quad_combine (fun a b=>labelled (l+1) a b 0)
    (fun (a : Word s) (σ : Equiv.Perm (Fin s))=>a ∘ σ) (fun _ σ=>exchange (l+1) σ)]
  simp [one_div,assign,signed]
  exact Or.inl rfl

end
end FQHEResearch.StaticD05.ChartBinding
