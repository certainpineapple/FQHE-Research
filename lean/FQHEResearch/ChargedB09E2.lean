import FQHEResearch.ChargedB09E2A

/-! Bounded batches of electronic elimination at spin 2. -/

namespace FQHEResearch.ChargedB09.Electronic.E2
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem r1422 : run proofData.verify 1422 4 = true := by decide +kernel
theorem thru1426 : run proofData.verify 0 1426 = true := run_join (n:=1422) (m:=4) thru1422 r1422
private theorem r1426 : run proofData.verify 1426 4 = true := by decide +kernel
theorem thru1430 : run proofData.verify 0 1430 = true := run_join (n:=1426) (m:=4) thru1426 r1426
private theorem r1430 : run proofData.verify 1430 4 = true := by decide +kernel
theorem thru1434 : run proofData.verify 0 1434 = true := run_join (n:=1430) (m:=4) thru1430 r1430
private theorem r1434 : run proofData.verify 1434 4 = true := by decide +kernel
theorem thru1438 : run proofData.verify 0 1438 = true := run_join (n:=1434) (m:=4) thru1434 r1434
private theorem r1438 : run proofData.verify 1438 4 = true := by decide +kernel
theorem thru1442 : run proofData.verify 0 1442 = true := run_join (n:=1438) (m:=4) thru1438 r1438
private theorem r1442 : run proofData.verify 1442 3 = true := by decide +kernel
theorem thru1445 : run proofData.verify 0 1445 = true := run_join (n:=1442) (m:=3) thru1442 r1442
private theorem r1445 : run proofData.verify 1445 3 = true := by decide +kernel
theorem thru1448 : run proofData.verify 0 1448 = true := run_join (n:=1445) (m:=3) thru1445 r1445
private theorem r1448 : run proofData.verify 1448 4 = true := by decide +kernel
theorem thru1452 : run proofData.verify 0 1452 = true := run_join (n:=1448) (m:=4) thru1448 r1448
private theorem r1452 : run proofData.verify 1452 4 = true := by decide +kernel
theorem thru1456 : run proofData.verify 0 1456 = true := run_join (n:=1452) (m:=4) thru1452 r1452
private theorem r1456 : run proofData.verify 1456 3 = true := by decide +kernel
theorem thru1459 : run proofData.verify 0 1459 = true := run_join (n:=1456) (m:=3) thru1456 r1456
private theorem r1459 : run proofData.verify 1459 3 = true := by decide +kernel
theorem thru1462 : run proofData.verify 0 1462 = true := run_join (n:=1459) (m:=3) thru1459 r1459
private theorem r1462 : run proofData.verify 1462 3 = true := by decide +kernel
theorem thru1465 : run proofData.verify 0 1465 = true := run_join (n:=1462) (m:=3) thru1462 r1462
private theorem r1465 : run proofData.verify 1465 4 = true := by decide +kernel
theorem thru1469 : run proofData.verify 0 1469 = true := run_join (n:=1465) (m:=4) thru1465 r1465
private theorem r1469 : run proofData.verify 1469 4 = true := by decide +kernel
theorem thru1473 : run proofData.verify 0 1473 = true := run_join (n:=1469) (m:=4) thru1469 r1469
private theorem r1473 : run proofData.verify 1473 3 = true := by decide +kernel
theorem thru1476 : run proofData.verify 0 1476 = true := run_join (n:=1473) (m:=3) thru1473 r1473
private theorem r1476 : run proofData.verify 1476 3 = true := by decide +kernel
theorem thru1479 : run proofData.verify 0 1479 = true := run_join (n:=1476) (m:=3) thru1476 r1476
private theorem r1479 : run proofData.verify 1479 3 = true := by decide +kernel
theorem thru1482 : run proofData.verify 0 1482 = true := run_join (n:=1479) (m:=3) thru1479 r1479
private theorem r1482 : run proofData.verify 1482 2 = true := by decide +kernel
theorem thru1484 : run proofData.verify 0 1484 = true := run_join (n:=1482) (m:=2) thru1482 r1482
private theorem r1484 : run proofData.verify 1484 3 = true := by decide +kernel
theorem thru1487 : run proofData.verify 0 1487 = true := run_join (n:=1484) (m:=3) thru1484 r1484
private theorem r1487 : run proofData.verify 1487 3 = true := by decide +kernel
theorem thru1490 : run proofData.verify 0 1490 = true := run_join (n:=1487) (m:=3) thru1487 r1487
private theorem r1490 : run proofData.verify 1490 2 = true := by decide +kernel
theorem thru1492 : run proofData.verify 0 1492 = true := run_join (n:=1490) (m:=2) thru1490 r1490

theorem valid : proofData.Valid := ⟨allMasks,thru1492⟩

end FQHEResearch.ChargedB09.Electronic.E2
