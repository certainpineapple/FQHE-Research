import FQHEResearch.ChargedF05Symbols
import FQHEResearch.JainA02ClusterLie

/-! The derivative of an augmented power sum in the two copies. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n j k : ℕ}

abbrev Twin (n : ℕ) := V (chargedDoubleDim n)

def embed (n : ℕ) : V n →ₐ[ℂ] Twin n := rename (fun i => chargedDoubleSlot n i 0)

def diag (n : ℕ) : Twin n →ₐ[ℂ] V n := rename (chargedDoubleDiag n)

theorem diag_rename (n : ℕ) (b : Fin 2) (F : V n) :
    diag n (rename (fun i => chargedDoubleSlot n i b) F) = F := by
  rw [diag,rename_rename]
  simp [Function.comp_def,chargedDoubleDiag_slot,show (fun i : Fin n => i) = id from rfl]

theorem diag_input (n p : ℕ) : diag n (chargedPowerResidueInput p (1 : V n)) = base p n := by
  rw [chargedPowerResidueInput,map_mul,map_pow,diag_rename,diag_rename,mul_one,
    base,pow_succ']

theorem input_mul (p : ℕ) (F G : V n) : chargedPowerResidueInput p (F*G) =
    embed n F * chargedPowerResidueInput p G := by
  simp only [chargedPowerResidueInput,embed,map_mul]
  ring

def gen (q : Chart k j) (n r : ℕ) := embed n (realize q n (X (.inr (r+1))))

theorem grad (q : Chart k j) (r : ℕ) (i : Fin (n+1)) (b : Fin 2) :
    chargedPartial (chargedDoubleSlot (n+1) i b) (gen q (n+1) r) =
      if b = 0 then C ((r:ℂ)+1) * X (chargedDoubleSlot (n+1) i 0)^r else 0 := by
  let d := chargedDoubleSlot (n+1) i b
  have h (l : Fin (n+1)) : chargedDoubleSlot (n+1) l 0 = d ↔ l = i ∧ b = 0 := by
    constructor
    · intro he
      have hl : l = i := by
        simpa only [d,chargedDoubleDiag_slot] using congrArg (chargedDoubleDiag (n+1)) he
      subst l
      refine ⟨rfl,?_⟩
      fin_cases b
      · rfl
      · exact False.elim (chargedDoubleSlot_xy_ne _ _ he)
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [gen,embed,realize,aeval_X,Sum.elim_inr,powers,map_add,rename_C,
    map_sum,map_pow,rename_X,chargedPartial_add,chargedPartial_C,zero_add,
    JainA02ClusterLie.partial_sum,chargedPartial_Xpow,Nat.add_sub_cancel]
  erw [chargedPartial_C (q:=chargedDoubleDim n+1) (chargedDoubleSlot (n+1) i b) (marked q (r+1)),zero_add]
  unfold d at h
  simp_rw [h]
  by_cases hb : b = 0
  · simp only [h,hb,and_true,if_pos,Finset.sum_ite_eq',Finset.mem_univ,
      map_add,map_one,map_natCast,Nat.cast_succ]
  · simp [h,hb]

end FQHEResearch.OrbitalWindow.Mark
