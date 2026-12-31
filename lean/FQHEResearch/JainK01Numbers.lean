import FQHEResearch.JainK01Exact

/-! Paper II, Appendix A.2. Integer entries for the two endpoint
calculations. Encode a label (a,r) by 3a+r. -/

namespace FQHEResearch.JainK01Numbers
open FQHEResearch.JainK01Exact

def ordinaryZ : Entry := fun z b x =>
  if x + z%3 = b + z/3 then
    if z%3 = 0 then 1 else if z%3 = 1 then b else (b : ℤ)*(b-1)
  else 0

def projectedZ (M : ℕ) : Entry := fun z b x =>
  if x + z%3 = b + z/3 then
    if z%3 = 0 then ((M : ℤ)+1-x)*((M : ℤ)+2-x)
    else if z%3 = 1 then ((x : ℤ)+1)*((M : ℤ)+1-x) else ((x : ℤ)+1)*(x+2)
  else 0

def firstSix := [0,1,2,5,8,10]
def sixRows := [2,1,5,0,4,8]
def nine := [0,1,2,5,8,11,14,15,16]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem six_value :
    contract ordinaryZ firstSix sixRows (List.range 6) (List.range 6) = 407952 := by
  decide +kernel

end FQHEResearch.JainK01Numbers
