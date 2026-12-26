import FQHEResearch.JainRDNormalized

namespace FQHEResearch.JainCurveProbeWords
open FQHEResearch.JainRDNativeRows

/-- List form of the already verified true R/D ordered row product.
This is just a convenient representation of the specified words. -/
noncomputable def rdListRows (x : ℝ) : List Bool→(ℝ×ℝ)→(ℝ×ℝ)
  | [],z => z
  | a::w,z => rdListRows x w (rdRowStep x a z)

theorem rdListRows_get (x : ℝ) (w : List Bool) (z : ℝ×ℝ) :
    rdListRows x w z=rdRowProduct x w.length (fun i=>w.get i) z := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    simpa [rdListRows,rdRowProduct] using ih (rdRowStep x a z)

theorem rdListRows_append (x : ℝ) (w v : List Bool) (z : ℝ×ℝ) :
    rdListRows x (w++v) z=rdListRows x v (rdListRows x w z) := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append,rdListRows]; exact ih _

def drBlocks : ℕ→List Bool
  | 0 => []
  | j+1 => true::false::drBlocks j

theorem drBlocks_length (j : ℕ) : (drBlocks j).length=2*j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [drBlocks,ih]; omega

theorem rdListRows_R_fill (x a : ℝ) (r : ℕ) :
    rdListRows x (List.replicate r false) (a,0)=(a,0) := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [List.replicate_succ,rdListRows,rdRowStep] using ih

theorem rdListRows_DR (x : ℝ) (j : ℕ) (a : ℝ) :
    rdListRows x (drBlocks j) (a,0)=(a*(-(x+2))^j,0) := by
  induction j generalizing a with
  | zero => simp [drBlocks,rdListRows]
  | succ j ih =>
    simp only [drBlocks,rdListRows,rdRowStep,if_pos rfl,if_true,Bool.false_eq_true,
      if_false,Prod.fst,Prod.snd,zero_mul,sub_zero]
    rw [ih]
    apply Prod.ext <;> simp [pow_succ] <;> ring

/-- Literal words measured in Eq26, with separator R followed by
j DR blocks and final R fill. -/
def prefixA : List Bool := [false,false,false]
def prefixB : List Bool := [false,true,false]
def prefixC : List Bool := [true,true,false]

theorem prefixA_row (x : ℝ) :
    rdListRows x prefixA (x,2-x)=(x,0) := by simp [prefixA,rdListRows,rdRowStep]

theorem prefixB_row (x : ℝ) :
    rdListRows x prefixB (x,2-x)=(-(x+2)*x,0) := by
  simp [prefixB,rdListRows,rdRowStep] <;> ring

theorem prefixC_row (x : ℝ) :
    rdListRows x prefixC (x,2-x)=(12*x,0) := by
  simp [prefixC,rdListRows,rdRowStep] <;> ring

noncomputable def rawList (x : ℝ) (w : List Bool) : ℝ :=
  let z := rdListRows x w (x,2-x)
  z.1*x+z.2*(x-2)

def probeWord (j r : ℕ) : List Bool :=
  false::(drBlocks j++List.replicate r false)

theorem probeWord_length (j r : ℕ) : (probeWord j r).length=1+2*j+r := by
  simp [probeWord,drBlocks_length] <;> omega

/-- §3's d−1 independent X² times translated powers, exact
raw (X² times normalized) transfer measurement. -/
theorem probeWord_raw (x : ℝ) (j r : ℕ) :
    rawList x (probeWord j r)=x^2*(-(x+2))^j := by
  unfold rawList probeWord
  simp only [rdListRows,rdRowStep,Bool.false_eq_true,if_false]
  rw [rdListRows_append,rdListRows_DR,rdListRows_R_fill]
  simp <;> ring

/-- Eq26 A,B,C raw measurements for the actual three prefix
words; the identical spectator suffix is appended in each. -/
theorem Eq26_raw (x : ℝ) (j r : ℕ) :
    rawList x (prefixA++drBlocks j++List.replicate r false)=x^2*(-(x+2))^j ∧
    rawList x (prefixB++drBlocks j++List.replicate r false)=x^2*(-(x+2))^j*(-(x+2)) ∧
    rawList x (prefixC++drBlocks j++List.replicate r false)=x^2*(-(x+2))^j*12 := by
  constructor
  · unfold rawList
    rw [rdListRows_append,rdListRows_append,prefixA_row,rdListRows_DR,rdListRows_R_fill]
    simp <;> ring
  · constructor
    · unfold rawList
      rw [rdListRows_append,rdListRows_append,prefixB_row,rdListRows_DR,rdListRows_R_fill]
      simp <;> ring
    · unfold rawList
      rw [rdListRows_append,rdListRows_append,prefixC_row,rdListRows_DR,rdListRows_R_fill]
      simp <;> ring

/-- Exact length of the specified spectator word in §6. -/
theorem Eq26_length (n d j : ℕ) (hn : 5≤n) (hd : d=(n+1)/2)
    (hj : j≤d-3) :
    (prefixA++drBlocks j++List.replicate (n-5-2*j) false).length=n-2 ∧
    (prefixB++drBlocks j++List.replicate (n-5-2*j) false).length=n-2 ∧
    (prefixC++drBlocks j++List.replicate (n-5-2*j) false).length=n-2 := by
  have hh : 3≤d := by omega
  simp [prefixA,prefixB,prefixC,drBlocks_length] <;> omega

end FQHEResearch.JainCurveProbeWords
