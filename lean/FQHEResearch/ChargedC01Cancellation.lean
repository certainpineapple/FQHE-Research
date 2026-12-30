import FQHEResearch.ChargedC01Gauge
import FQHEResearch.ChargedC01Marked

/-! Simultaneous polynomial regularity at all marks. The map m
indicates which marked row, if any, acts in each electron slot. -/

open MvPolynomial Finset
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal
noncomputable section

variable {r q : ℕ} {i : Fin r} {x : Fin (q+1) → ℂ} {t : Args r}

abbrev Marks (q r : ℕ) := Fin (q+1) → Option (Fin r)

def input (p : ℕ) (t : Args r) (m : Marks q r) (u : Args r) : P q :=
  C (gauge p t u univ) *
    (∏ a, ∏ j, factor p t u a (m a) j) * chargedVandermonde^p

def packet (p : ℕ) (t : Args r) (m : Marks q r) (i : Fin r) (b : Fin q)
    (u : Args r) : P q :=
  (chargedDifference 0 b.succ ^ p * shift p t u b.succ i) *
    ∏ j ∈ univ.erase i, factor p t u b.succ (m b.succ) j

theorem packet_mark (p : ℕ) (hx : x 0 = t i) (m : Marks q r) (b : Fin q) :
    AtMark i x (packet p t m i b) := by
  apply (marked_pair p hx b).mul
  exact atMark_prod _ (fun j u => factor p t u b.succ (m b.succ) j)
    fun j hj => marked_other p t (mem_erase.mp hj).1 _ _

theorem input_split (p : ℕ) {m : Marks q r} (hm : m 0 = some i)
    (hu : ∀ b : Fin q, m b.succ ≠ some i) (u : Args r) :
    input p t m u =
      (∏ j ∈ univ.erase i, shift p t u 0 j * C (bond p t u i j)) *
      C (gauge p t u (univ.erase i)) *
      (∏ b, packet p t m i b u) *
      rename Fin.succ (chargedVandermonde (q:=q) ^ p) := by
  have he : (∏ j, factor p t u 0 (m 0) j) =
      ∏ j ∈ univ.erase i, shift p t u (0 : Fin (q+1)) j := by
    rw [← mul_prod_erase _ _ (mem_univ i),show factor p t u 0 (m 0) i = (1 : P q)
      from if_pos hm,one_mul]
    apply prod_congr rfl
    intro j hj
    exact if_neg (by rw [hm]; exact fun h => (mem_erase.mp hj).1 (Option.some.inj h).symm)
  have hb (b : Fin q) : (∏ j, factor p t u b.succ (m b.succ) j) =
      shift p t u b.succ i * ∏ j ∈ univ.erase i, factor p t u b.succ (m b.succ) j := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact congrArg (· * _) (if_neg (hu b))
  rw [input,gauge_split p t u i,Fin.prod_univ_succ,he,chargedVandermonde_head]
  simp only [packet,hb,map_mul,map_prod,map_pow,mul_pow,prod_pow,prod_mul_distrib]
  ring

theorem input_mark (p : ℕ) {m : Marks q r} (hm : m 0 = some i)
    (hu : ∀ b : Fin q, m b.succ ≠ some i) (hx : x 0 = t i) :
    AtMark i x (input p t m) := by
  rw [show input p t m = _ from funext (input_split (t:=t) p hm hu)]
  apply AtMark.mul _ (marked_tail p)
  apply AtMark.mul _ (atMark_prod _ (packet p t m i) fun b _ => packet_mark p hx m b)
  apply AtMark.mul
  · exact atMark_prod _ (fun j u => shift p t u 0 j * C (bond p t u i j))
      fun j hj => marked_bond p hx (mem_erase.mp hj).1
  · simp only [AtMark,chargedPartial_C,map_zero,eval_C]
    exact (gauge_free p t _ (by simp)).flat

end
end FQHEResearch.ChargedC01
