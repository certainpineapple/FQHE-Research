import FQHEResearch.JainJK02MatchingCoefficient

open scoped BigOperators
namespace FQHEResearch.JainJK02MatchingWeight
open JainJK02MatchingExponent JainJK02MatchingSets

variable {N : ℕ}

theorem endpointExp_sum (T : Finset (Fin (N+1)×Fin (N+1))) :
    (∑ i,endpointExp T i)=2*T.card := by
  classical
  simp_rw [endpointExp_apply]
  rw [Finset.sum_comm]
  have he (e : Fin (N+1)×Fin (N+1)) :
      (∑ i : Fin (N+1), ((if e.1=i then 1 else 0)+(if e.2=i then 1 else 0)))=2 := by
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq',eq_comm]
  simp_rw [he]
  simp [mul_comm]

/-- Exact manuscript pairing weight. Pair endpoints each retain
B/q; the edge factor carries q. Thus each disjoint pair leaves
exactly the required factor q⁻¹, not q or q⁻². -/
theorem matching_weight (T : Finset (Fin (N+1)×Fin (N+1)))
    (hT : disjointEndpoints T) (hloop : ∀ e∈T,e.1≠e.2)
    (q : ℂ) (hq : q≠0) (d : Fin (N+1)×Fin (N+1)→ℂ)
    (a b s : Fin (N+1)→ℂ) :
    (∏ e∈T,q*d e)*
      (∏ i, if endpointExp T i=1 then b i/q else a i+(q*s i)*(b i/q)) =
      (q⁻¹)^T.card*(∏ e∈T,d e)*
      (∏ i,if endpointExp T i=1 then b i else a i+s i*b i) := by
  have hVertex (i : Fin (N+1)) :
      (if endpointExp T i=1 then b i/q else a i+(q*s i)*(b i/q)) =
      (q⁻¹)^(endpointExp T i)*(if endpointExp T i=1 then b i else a i+s i*b i) := by
    have hi := endpointExp_le_one T hT hloop i
    have h : endpointExp T i=0 ∨ endpointExp T i=1 := by omega
    rcases h with h|h
    · simp only [h,pow_zero,one_mul,zero_ne_one,if_false,div_eq_mul_inv]
      calc
        _=a i+(q*q⁻¹)*(s i*b i):=by ring
        _=_:=by rw [mul_inv_cancel₀ hq,one_mul]
    · simp [h,div_eq_mul_inv,mul_comm]
  simp_rw [hVertex]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_pow_eq_pow_sum,endpointExp_sum]
  rw [show 2*T.card=T.card+T.card by omega,pow_add]
  calc
    _=(q^T.card*(q⁻¹)^T.card)*(q⁻¹)^T.card*(∏ e∈T,d e)*
      (∏ i,if endpointExp T i=1 then b i else a i+s i*b i):=by ring
    _=_:=by rw [← mul_pow,mul_inv_cancel₀ hq,one_pow,one_mul]

end FQHEResearch.JainJK02MatchingWeight
