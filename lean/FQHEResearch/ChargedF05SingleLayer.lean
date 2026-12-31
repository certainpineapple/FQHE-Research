import FQHEResearch.ChargedF05SingleTableSymbol
import FQHEResearch.ChargedF05ExactImage

/-! The maximal single-pair residual is completely lifted into
the row image, with exact physical amplitudes. -/
open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02Eq15Product JainA02Eq14Factors JainA02PhysicalDelta
open JainA05RowPermutation JainA05LocalRows JainA05LocalKernel

variable {n p : ℕ}

theorem specialize_Eq14_single (w : ℂ) :
    specializeChart (s:=n+1) (fun _ : Fin 1 => w) (Eq14GroupedFactor 1 (n+1)) =
      pinned (n+1) w ^ 2 * (chargedVandermonde : V (n+1)) ^ 2 := by
  classical
  letI : IsEmpty (CenterEdge 1) := ⟨fun e => by
    have h := e.prop
    have h0 : e.val.1 = e.val.2 := Subsingleton.elim _ _
    rw [h0] at h
    exact (lt_irrefl _ h)⟩
  unfold Eq14GroupedFactor
  simp only [map_mul,map_prod,map_pow,map_sub,specializeChart,aeval_X,
    Sum.elim_inl,Sum.elim_inr,Finset.univ_eq_empty,Finset.prod_empty,one_mul,
    Fintype.prod_prod_type,Fin.prod_univ_one]
  have hm : (∏ i : Fin (n+1), (C w - X i : V (n+1))^2) =
      pinned (n+1) w ^ 2 := by
    rw [pinned,← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [hm,Finset.prod_pow,charged_eq_Delta] <;> rfl

/-- A K vector whose two-center divided read is identically zero
is already in U. This uses the exact all-center physical single
pair lift, followed by the zero-pair residual theorem. -/
theorem single_layer_mem (hp : 2 ≤ p) {F : P (n+4)} (hF : F ∈ K (n+4) p)
    (hzero : ∀ u v : ℂ, u ≠ v → twoRead (n:=n) p u v F = 0) :
    F ∈ JainA05LocalRows.U (n+4) p := by
  obtain ⟨Q,hQ,hres⟩ := K_division (by omega : 1 ≤ p) hF
  have hQ' := hQ
  rw [← charged_eq_Delta] at hQ'
  have hd : rename (doubleChart (n+1)) Q = 0 := by
    apply twoRead_zero_chart (p:=p) (by omega)
    intro u v huv
    rw [← hQ']
    exact hzero u v huv
  obtain ⟨T,hT,hSym⟩ := singleChart_factor hres hd
  obtain ⟨A,hA⟩ := single_table_symbol_exists T hSym
  have hb : Built p (fun q : Chart 1 0 => realize q (n+3) A) :=
    single_table hp (fun q => all_normal (n:=n+1) (by omega) q) A
  have hI := built_one_image (n:=n+2) (by omega : 1 ≤ p) hb
  have h := (I1 p (n+2)).smul_mem ((p-1).factorial:ℂ) hI
  apply oneRead_image_mem (n:=n+2) (by omega) hF
  change (fun q : Chart 1 0 => ((p-1).factorial:ℂ) •
    (amp p (n+2) q * (base p (n+3) * realize q (n+3) A))) ∈ I1 p (n+2) at h
  convert h using 1
  funext q
  have hw : (fun _ : Fin 1 => q.w 0) = q.w := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hQ',read_one,← specialize_single (n+3),hT,map_mul,
    specialize_Eq14_single,hw,hA]
  simp only [oneInput,cross,amp,base,wall_one,smul_eq_C_mul]
  have h1 : 2*(p-1)+2=2*p := by omega
  have h2 : p-1+2=p+1 := by omega
  congr 1
  calc
    _ = (pinned (n+3) (q.w 0)^(2*(p-1)) * pinned (n+3) (q.w 0)^2) *
        ((chargedVandermonde : V (n+3))^(p-1) * chargedVandermonde^2) *
          realize q (n+3) A := by ring
    _ = _ := by rw [← pow_add,← pow_add,h1,h2,mul_assoc]

end FQHEResearch.OrbitalWindow.Mark
