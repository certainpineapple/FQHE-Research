import FQHEResearch.ChargedB06Ordinary

/-! Weight spaces of the actual two-level image. Linear independence
rules out cancellations between the different Slater labels. -/

open Module
namespace FQHEResearch.ChargedB06.Shell
open JainA02PhysicalHilbert JainA02FluxOperators JainA02FluxEigen
open Exciton (polynomial)

variable {p : ℕ}

theorem diagonal_span {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
    {x : I → V} (hx : LinearIndependent ℂ x) (w : I → ℤ)
    (A : V →ₗ[ℂ] V) (ha : ∀ i, A (x i) = (w i:ℂ) • x i)
    (b : ℤ) (v : V) :
    v ∈ Submodule.span ℂ (Set.range (x ∘ (Subtype.val : {i // w i = b} → I))) ↔
      v ∈ Submodule.span ℂ (Set.range x) ∧ A v = (b:ℂ) • v := by
  constructor
  · intro hv
    have h : Submodule.span ℂ (Set.range (x ∘ (Subtype.val : {i // w i = b} → I))) ≤
        Submodule.span ℂ (Set.range x) ⊓ LinearMap.ker (A - (b:ℂ) • LinearMap.id) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine ⟨Submodule.subset_span ⟨i.val,rfl⟩,?_⟩
      rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        Function.comp_apply,ha,i.property,sub_self]
    simpa only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,sub_eq_zero] using h hv
  · rintro ⟨hv,he⟩
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    have hz : ∑ i, (c i * ((w i:ℂ) - (b:ℂ))) • x i = 0 := by
      rw [map_sum,Finset.smul_sum] at he
      simp only [map_smul,ha,smul_comm (b:ℂ) (c _)] at he
      simp only [mul_smul,sub_smul,smul_sub,Finset.sum_sub_distrib,he,sub_self]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : w i = b
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · have hne : (w i:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
      rw [(mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hx _ hz i)).resolve_right hne,
        zero_smul]
      exact Submodule.zero_mem _

noncomputable abbrev magnetic (p l : ℕ) :=
  JainA09Multiplicity.weight Finset.univ (cf p) (8*(p*7+3)/2-l)

theorem magnetic_axis (p l : ℕ) (hl : l ≤ 5) (x : H 7 (p*7+3)) :
    x ∈ magnetic p l ↔ x ∈ cf p ∧ Exciton.twiceZ _ _ x = ((2*(l:ℤ):ℤ):ℂ) • x := by
  have he : weightAt (N:=7) (p*7+3) Finset.univ (8*(p*7+3)/2-l) = ((2*(l:ℤ):ℤ):ℂ) := by
    rw [weightAt,Finset.card_univ,Fintype.card_fin]
    have h : 8*(p*7+3) = 2*(8*(p*7+3)/2-l)+2*l := by omega
    have hh := congrArg (Nat.cast : ℕ → ℂ) h
    push_cast at hh ⊢
    linear_combination hh
  rw [magnetic,JainA09Multiplicity.weight,Submodule.mem_inf,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,he]

theorem magnetic_count (hp : 1 ≤ p) (l : ℕ) (hl : l ≤ 5) :
    finrank ℂ (magnetic p l) = character l := by
  let L := polynomial 7 (p*7+3)
  have he : (magnetic p l).map L = branch p 0 (fun i : At l => i.val) := by
    ext v
    unfold branch
    rw [diagonal_span (projected_independent p hp 0) weight _ (projected_z hp),
      projected_span hp]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hu,hz⟩ := (magnetic_axis _ _ hl x).mp hx
      exact ⟨hu,by unfold L; rw [← Exciton.polynomial_twiceZ,hz,map_smul]⟩
    · rintro ⟨hv,hz⟩
      rw [← cf_image hp] at hv
      obtain ⟨x,hx,rfl⟩ := hv
      refine ⟨x,(magnetic_axis _ _ hl x).mpr ⟨hx,?_⟩,rfl⟩
      apply Exciton.polynomial_injective
      rw [Exciton.polynomial_twiceZ,map_smul,hz]
  rw [(Submodule.equivMapOfInjective L (Exciton.polynomial_injective _ _) _).finrank_eq,
    he,weight_span _ hp]

end FQHEResearch.ChargedB06.Shell
