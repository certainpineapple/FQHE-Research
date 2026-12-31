import FQHEResearch.ChargedB09E0B

/-! Bounded batches of electronic elimination at spin 0. -/

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem r1492 : run proofData.verify 1492 2 = true := by decide +kernel
theorem thru1494 : run proofData.verify 0 1494 = true := run_join (n:=1492) (m:=2) thru1492 r1492
private theorem r1494 : run proofData.verify 1494 2 = true := by decide +kernel
theorem thru1496 : run proofData.verify 0 1496 = true := run_join (n:=1494) (m:=2) thru1494 r1494
private theorem r1496 : run proofData.verify 1496 2 = true := by decide +kernel
theorem thru1498 : run proofData.verify 0 1498 = true := run_join (n:=1496) (m:=2) thru1496 r1496
private theorem r1498 : run proofData.verify 1498 2 = true := by decide +kernel
theorem thru1500 : run proofData.verify 0 1500 = true := run_join (n:=1498) (m:=2) thru1498 r1498
private theorem r1500 : run proofData.verify 1500 2 = true := by decide +kernel
theorem thru1502 : run proofData.verify 0 1502 = true := run_join (n:=1500) (m:=2) thru1500 r1500
private theorem r1502 : run proofData.verify 1502 2 = true := by decide +kernel
theorem thru1504 : run proofData.verify 0 1504 = true := run_join (n:=1502) (m:=2) thru1502 r1502
private theorem r1504 : run proofData.verify 1504 2 = true := by decide +kernel
theorem thru1506 : run proofData.verify 0 1506 = true := run_join (n:=1504) (m:=2) thru1504 r1504
private theorem r1506 : run proofData.verify 1506 2 = true := by decide +kernel
theorem thru1508 : run proofData.verify 0 1508 = true := run_join (n:=1506) (m:=2) thru1506 r1506
private theorem r1508 : run proofData.verify 1508 2 = true := by decide +kernel
theorem thru1510 : run proofData.verify 0 1510 = true := run_join (n:=1508) (m:=2) thru1508 r1508
private theorem r1510 : run proofData.verify 1510 2 = true := by decide +kernel
theorem thru1512 : run proofData.verify 0 1512 = true := run_join (n:=1510) (m:=2) thru1510 r1510
private theorem r1512 : run proofData.verify 1512 2 = true := by decide +kernel
theorem thru1514 : run proofData.verify 0 1514 = true := run_join (n:=1512) (m:=2) thru1512 r1512

theorem valid : proofData.Valid := ⟨allMasks,thru1514⟩

end FQHEResearch.ChargedB09.Electronic.E0
