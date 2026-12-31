import FQHEResearch.PairedH03Test

/-! The two squared Vandermondes in a paired seed force every
unshifted pair to contain a member of the smaller color group. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open PairedH01

variable {n : ℕ} {K L : Finset (Fin n)}
  {v : Fin (N+1) → Fin n × Bool} {z : Fin n → ℂ}

theorem test_square {S : Finset (Fin (N+1))}
    (hn : testEval z v (squareDelta S) ≠ 0) : Set.InjOn v S := by
  intro i hi j hj he
  by_contra h
  obtain ⟨Q,hQ⟩ := squareDelta_dvd S hi hj h
  apply hn
  rw [hQ,map_mul,map_pow,map_sub,testEval,eval₂Hom_X',eval₂Hom_X',
    Function.comp_apply,Function.comp_apply,he,sub_self,zero_pow (by decide),zero_mul]

theorem test_core (H : Scene v K L) (h : a < K.card) (e : Coloring N a b) (z : Fin n → ℂ) :
    testEval z v (core e) = 0 := by
  by_contra hn
  rw [core,map_mul,map_pow] at hn
  have hr := test_square (right_ne_zero_of_mul hn)
  have hb := test_square (show testEval z v (squareDelta (LeftGroup e)) ≠ 0 from
    fun he => hn (by rw [he,zero_pow (by decide),zero_mul]))
  have hs : Split v (LeftGroup e) := by
    refine ⟨?_,hb⟩
    intro i hi l hl he
    exact hr (mem_compl.mpr (mem_sdiff.mp hi).2) (mem_compl.mpr (mem_sdiff.mp hl).2) he
  have hm : ∑ i, bit K i ≤ ∑ i, (slots v i false ∩ LeftGroup e).card :=
    sum_le_sum fun i _ => hs.base_le H i
  have ht := fixed_count v (LeftGroup e)
  rw [(card_groups e).1] at ht
  rw [sum_bit] at hm
  omega

theorem test_average (H : Scene v K L) (h : a < K.card) (z : Fin n → ℂ)
    (q : Poly (PairVar a b)) : testEval z v (average N q) = 0 := by
  rw [average,map_sum]
  apply sum_eq_zero
  intro e _
  rw [seed,map_mul,test_core H h,zero_mul]

end FQHEResearch.PairedH03
