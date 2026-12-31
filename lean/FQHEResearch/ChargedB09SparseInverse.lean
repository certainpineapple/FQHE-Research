import FQHEResearch.ChargedB09ProbeCoupling
import FQHEResearch.ChargedB09SingleHoles

namespace FQHEResearch.ChargedB09
open JainA02GlobalRaise JainA02OriginalSinglet JainA02FluxOperators

private theorem card_toFinset_nodup {α : Type*} [DecidableEq α] (l : List α)
    (hn : l.Nodup) : l.toFinset.card=l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    have hn' : a ∉ l.toFinset := fun h => ha (List.mem_toFinset.mp h)
    rw [List.toFinset_cons,Finset.card_insert_of_not_mem hn',ih ht,List.length_cons]

def wordConfig (k r : ℕ) : Finset (ShellRow k) :=
  Finset.univ.filter fun i => r.testBit i.val = true

theorem wordConfig_word (k r : ℕ) (hr : r < 2^(14+2*k)) :
    configWord (wordConfig k r) = r := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [configWord_bit]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro ht
    have hb : j < 14+2*k := by
      by_contra! hn
      have hz := Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) hn))
      rw [ht] at hz
      contradiction
    exact ⟨⟨j,hb⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩

theorem wordConfig_image (k r : ℕ) :
    (wordConfig k r).image Fin.val = (occupied k r).toFinset := by
  ext j
  rw [List.mem_toFinset,occupied_mem_bit]
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i.isLt,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨hj,hbit⟩
    exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbit⟩,rfl⟩

theorem wordConfig_high_image (k r : ℕ) :
    (highRows (wordConfig k r)).image Fin.val =
      ((occupied k r).filter (fun a => decide (10≤a))).toFinset := by
  ext j
  rw [List.mem_toFinset,List.mem_filter,occupied_mem_bit]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hw,hh⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i.isLt,(Finset.mem_filter.mp hw).2⟩,hh⟩
  · rintro ⟨⟨hj,hbit⟩,hh⟩
    exact Finset.mem_image.mpr ⟨⟨j,hj⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbit⟩,hh⟩,rfl⟩

/-- Original valid word yields a genuine finite exterior configuration
with the original high count and fixed magnetic grade. -/
theorem valid_wordConfig {k h L r : ℕ} (hv : valid k h L r = true) :
    ∃ S : ExteriorRows k h, configWord S.val=r ∧ ExteriorGrade S L := by
  unfold valid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨hr,hlen⟩,hcount⟩,hg⟩ := hv
  have hcard : (wordConfig k r).card=8 := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,wordConfig_image,
      card_toFinset_nodup _ (occupied_nodup k r),hlen]
  have hhigh : (highRows (wordConfig k r)).card=h := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,wordConfig_high_image,
      card_toFinset_nodup _ (List.Pairwise.filter _ (occupied_nodup k r)),hcount]
  let S : ExteriorRows k h := ⟨wordConfig k r,hcard,hhigh⟩
  have he : configWord S.val=r := wordConfig_word k r hr
  refine ⟨S,he,?_⟩
  rw [← he,occupied_configWord_list S,List.map_ofFn,List.map_ofFn,
    Fin.sum_ofFn,Fin.sum_ofFn] at hg
  exact hg

/-- Inverse normalization of a literal sparse row-word function on the
finite supported sector. No finite-sum truncation assumption is made. -/
noncomputable def normalizeSparse (k h : ℕ) (x : ℕ → ℂ) : ExteriorHilbert k h :=
  (WithLp.equiv 2 _).symm fun S => sqrtGauge S * x (configWord S.val)

theorem normalizeSparse_apply (k h : ℕ) (x : ℕ → ℂ) (S : ExteriorRows k h) :
    normalizeSparse k h x S = sqrtGauge S * x (configWord S.val) := rfl

theorem sparse_normalize_inverse (k h L : ℕ) (x : ℕ → ℂ)
    (hs : Supported k h L x) :
    sparseExteriorVector k h (normalizeSparse k h x) = x := by
  funext r
  classical
  by_cases he : ∃ S : ExteriorRows k h, configWord S.val=r
  · obtain ⟨S,rfl⟩ := he
    rw [sparseExteriorVector_at,normalizeSparse_apply]
    field_simp [sqrtGauge_ne S]
  · rw [sparseExteriorVector_outside _ _ _ _ he]
    by_contra hn
    obtain ⟨S,hS,_⟩ := valid_wordConfig (hs r (Ne.symm hn))
    exact he ⟨S,hS⟩

theorem normalizeSparse_grade (k h L : ℕ) (x : ℕ → ℂ)
    (hs : Supported k h L x) (S : ExteriorRows k h)
    (hn : normalizeSparse k h x S ≠ 0) : ExteriorGrade S L := by
  have hx : x (configWord S.val)≠0 := by
    intro h
    apply hn
    rw [normalizeSparse_apply,h,mul_zero]
  obtain ⟨T,hT,hg⟩ := valid_wordConfig (hs _ hx)
  have he : T=S := Subtype.ext (configWord_injective hT)
  rwa [he] at hg

theorem normalizeSparse_HW (k h L : ℕ) (x : ℕ → ℂ)
    (hs : Supported k h L x) (hh : Highest k x) :
    exteriorUpAction k h (normalizeSparse k h x) = 0 := by
  ext S
  rw [exteriorUp_pairing,sparse_normalize_inverse k h L x hs,hh,mul_zero]
  rfl

/-- Every actual sparse highest-weight witness gives a genuine
physical projected polynomial, at the original fixed angular grade.
This is the converse of the joint lift, not an injectivity claim. -/
theorem normalizeSparse_physical_HW (k h L : ℕ) (hk : k≤14) (x : ℕ → ℂ)
    (hs : Supported k h L x) (hh : Highest k x) :
    globalRaise (exteriorSynthesis k h (normalizeSparse k h x)) = 0 ∧
      globalEuler (exteriorSynthesis k h (normalizeSparse k h x)) =
        MvPolynomial.C ((68-L : ℤ):ℂ) * exteriorSynthesis k h (normalizeSparse k h x) := by
  let u := normalizeSparse k h x
  constructor
  · change raiseLinear (N:=7) Finset.univ (exteriorSynthesis k h u) = 0
    rw [← exteriorSynthesis_raise k h hk,normalizeSparse_HW k h L x hs hh,map_zero]
  · have he : exteriorDegreeAction k h u = ((68-L : ℤ):ℂ) • u := by
      ext S
      rw [exteriorDegree_apply]
      change (exteriorDegree S : ℂ)*u S = ((68-L : ℤ):ℂ)*u S
      by_cases hn : u S=0
      · simp [hn]
      · have hg := normalizeSparse_grade k h L x hs S hn
        have hdeg : exteriorDegree S = (68-L : ℤ) := by
          unfold ExteriorGrade at hg
          unfold exteriorDegree
          omega
        rw [hdeg]
    change eulerMap (exteriorSynthesis k h u) = _
    rw [← exteriorSynthesis_degree,he,map_smul,MvPolynomial.smul_eq_C_mul] <;> rfl

end FQHEResearch.ChargedB09
