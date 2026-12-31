import FQHEResearch.ChargedB09E1A
import FQHEResearch.ChargedB09E1Check000
import FQHEResearch.ChargedB09E1Check002
import FQHEResearch.ChargedB09E1Check004
import FQHEResearch.ChargedB09E1Check006
import FQHEResearch.ChargedB09E1Check008
import FQHEResearch.ChargedB09E1Check010
import FQHEResearch.ChargedB09E1Check012
import FQHEResearch.ChargedB09E1Check014
import FQHEResearch.ChargedB09E1Check016
import FQHEResearch.ChargedB09E1Check018
import FQHEResearch.ChargedB09E1Check020
import FQHEResearch.ChargedB09E1Check022
import FQHEResearch.ChargedB09E1Check024
import FQHEResearch.ChargedB09E1Check026
import FQHEResearch.ChargedB09E1Check028
import FQHEResearch.ChargedB09E1Check030
import FQHEResearch.ChargedB09E1Check032
import FQHEResearch.ChargedB09E1Check034
import FQHEResearch.ChargedB09E1Check036
import FQHEResearch.ChargedB09E1Check038
import FQHEResearch.ChargedB09E1Check040

namespace FQHEResearch.ChargedB09.Electronic.E1
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem r1384 : run proofData.verify 1384 3 = true := SplitTailB.r1384
private theorem r1387 : run proofData.verify 1387 3 = true := SplitTailB.r1387
private theorem r1390 : run proofData.verify 1390 3 = true := SplitTailB.r1390
private theorem r1393 : run proofData.verify 1393 3 = true := SplitTailB.r1393
private theorem r1396 : run proofData.verify 1396 3 = true := SplitTailB.r1396
private theorem r1399 : run proofData.verify 1399 3 = true := SplitTailB.r1399
private theorem r1402 : run proofData.verify 1402 3 = true := SplitTailB.r1402
private theorem r1405 : run proofData.verify 1405 4 = true := SplitTailB.r1405
private theorem r1409 : run proofData.verify 1409 3 = true := SplitTailB.r1409
private theorem r1412 : run proofData.verify 1412 3 = true := SplitTailB.r1412
private theorem r1415 : run proofData.verify 1415 4 = true := SplitTailB.r1415
private theorem r1419 : run proofData.verify 1419 3 = true := SplitTailB.r1419
private theorem r1422 : run proofData.verify 1422 3 = true := SplitTailB.r1422
private theorem r1425 : run proofData.verify 1425 3 = true := SplitTailB.r1425
private theorem r1428 : run proofData.verify 1428 3 = true := SplitTailB.r1428
private theorem r1431 : run proofData.verify 1431 2 = true := SplitTailB.r1431
private theorem r1433 : run proofData.verify 1433 3 = true := SplitTailB.r1433
private theorem r1436 : run proofData.verify 1436 3 = true := SplitTailB.r1436
private theorem r1439 : run proofData.verify 1439 3 = true := SplitTailB.r1439
private theorem r1442 : run proofData.verify 1442 3 = true := SplitTailB.r1442
private theorem r1445 : run proofData.verify 1445 4 = true := SplitTailB.r1445
private theorem r1449 : run proofData.verify 1449 3 = true := SplitTailB.r1449
private theorem r1452 : run proofData.verify 1452 3 = true := SplitTailB.r1452
private theorem r1455 : run proofData.verify 1455 2 = true := SplitTailB.r1455
private theorem r1457 : run proofData.verify 1457 3 = true := SplitTailB.r1457
private theorem r1460 : run proofData.verify 1460 3 = true := SplitTailB.r1460
private theorem r1463 : run proofData.verify 1463 2 = true := SplitTailB.r1463
private theorem r1465 : run proofData.verify 1465 2 = true := SplitTailB.r1465
private theorem r1467 : run proofData.verify 1467 2 = true := SplitTailB.r1467
private theorem r1469 : run proofData.verify 1469 2 = true := SplitTailB.r1469
private theorem r1471 : run proofData.verify 1471 3 = true := SplitTailB.r1471
private theorem r1474 : run proofData.verify 1474 3 = true := SplitTailB.r1474
private theorem r1477 : run proofData.verify 1477 3 = true := SplitTailB.r1477
private theorem r1480 : run proofData.verify 1480 3 = true := SplitTailB.r1480
private theorem r1483 : run proofData.verify 1483 3 = true := SplitTailB.r1483
private theorem r1486 : run proofData.verify 1486 3 = true := SplitTailB.r1486
private theorem r1489 : run proofData.verify 1489 3 = true := SplitTailB.r1489
private theorem r1492 : run proofData.verify 1492 3 = true := SplitTailB.r1492
private theorem r1495 : run proofData.verify 1495 2 = true := SplitTailB.r1495
private theorem r1497 : run proofData.verify 1497 2 = true := SplitTailB.r1497
private theorem r1499 : run proofData.verify 1499 2 = true := SplitTailB.r1499
private theorem r1501 : run proofData.verify 1501 1 = true := SplitTailB.r1501
theorem thru1387 : run proofData.verify 0 1387 = true := run_join (n:=1384) (m:=3) thru1384 r1384
theorem thru1390 : run proofData.verify 0 1390 = true := run_join (n:=1387) (m:=3) thru1387 r1387
theorem thru1393 : run proofData.verify 0 1393 = true := run_join (n:=1390) (m:=3) thru1390 r1390
theorem thru1396 : run proofData.verify 0 1396 = true := run_join (n:=1393) (m:=3) thru1393 r1393
theorem thru1399 : run proofData.verify 0 1399 = true := run_join (n:=1396) (m:=3) thru1396 r1396
theorem thru1402 : run proofData.verify 0 1402 = true := run_join (n:=1399) (m:=3) thru1399 r1399
theorem thru1405 : run proofData.verify 0 1405 = true := run_join (n:=1402) (m:=3) thru1402 r1402
theorem thru1409 : run proofData.verify 0 1409 = true := run_join (n:=1405) (m:=4) thru1405 r1405
theorem thru1412 : run proofData.verify 0 1412 = true := run_join (n:=1409) (m:=3) thru1409 r1409
theorem thru1415 : run proofData.verify 0 1415 = true := run_join (n:=1412) (m:=3) thru1412 r1412
theorem thru1419 : run proofData.verify 0 1419 = true := run_join (n:=1415) (m:=4) thru1415 r1415
theorem thru1422 : run proofData.verify 0 1422 = true := run_join (n:=1419) (m:=3) thru1419 r1419
theorem thru1425 : run proofData.verify 0 1425 = true := run_join (n:=1422) (m:=3) thru1422 r1422
theorem thru1428 : run proofData.verify 0 1428 = true := run_join (n:=1425) (m:=3) thru1425 r1425
theorem thru1431 : run proofData.verify 0 1431 = true := run_join (n:=1428) (m:=3) thru1428 r1428
theorem thru1433 : run proofData.verify 0 1433 = true := run_join (n:=1431) (m:=2) thru1431 r1431
theorem thru1436 : run proofData.verify 0 1436 = true := run_join (n:=1433) (m:=3) thru1433 r1433
theorem thru1439 : run proofData.verify 0 1439 = true := run_join (n:=1436) (m:=3) thru1436 r1436
theorem thru1442 : run proofData.verify 0 1442 = true := run_join (n:=1439) (m:=3) thru1439 r1439
theorem thru1445 : run proofData.verify 0 1445 = true := run_join (n:=1442) (m:=3) thru1442 r1442
theorem thru1449 : run proofData.verify 0 1449 = true := run_join (n:=1445) (m:=4) thru1445 r1445
theorem thru1452 : run proofData.verify 0 1452 = true := run_join (n:=1449) (m:=3) thru1449 r1449
theorem thru1455 : run proofData.verify 0 1455 = true := run_join (n:=1452) (m:=3) thru1452 r1452
theorem thru1457 : run proofData.verify 0 1457 = true := run_join (n:=1455) (m:=2) thru1455 r1455
theorem thru1460 : run proofData.verify 0 1460 = true := run_join (n:=1457) (m:=3) thru1457 r1457
theorem thru1463 : run proofData.verify 0 1463 = true := run_join (n:=1460) (m:=3) thru1460 r1460
theorem thru1465 : run proofData.verify 0 1465 = true := run_join (n:=1463) (m:=2) thru1463 r1463
theorem thru1467 : run proofData.verify 0 1467 = true := run_join (n:=1465) (m:=2) thru1465 r1465
theorem thru1469 : run proofData.verify 0 1469 = true := run_join (n:=1467) (m:=2) thru1467 r1467
theorem thru1471 : run proofData.verify 0 1471 = true := run_join (n:=1469) (m:=2) thru1469 r1469
theorem thru1474 : run proofData.verify 0 1474 = true := run_join (n:=1471) (m:=3) thru1471 r1471
theorem thru1477 : run proofData.verify 0 1477 = true := run_join (n:=1474) (m:=3) thru1474 r1474
theorem thru1480 : run proofData.verify 0 1480 = true := run_join (n:=1477) (m:=3) thru1477 r1477
theorem thru1483 : run proofData.verify 0 1483 = true := run_join (n:=1480) (m:=3) thru1480 r1480
theorem thru1486 : run proofData.verify 0 1486 = true := run_join (n:=1483) (m:=3) thru1483 r1483
theorem thru1489 : run proofData.verify 0 1489 = true := run_join (n:=1486) (m:=3) thru1486 r1486
theorem thru1492 : run proofData.verify 0 1492 = true := run_join (n:=1489) (m:=3) thru1489 r1489
theorem thru1495 : run proofData.verify 0 1495 = true := run_join (n:=1492) (m:=3) thru1492 r1492
theorem thru1497 : run proofData.verify 0 1497 = true := run_join (n:=1495) (m:=2) thru1495 r1495
theorem thru1499 : run proofData.verify 0 1499 = true := run_join (n:=1497) (m:=2) thru1497 r1497
theorem thru1501 : run proofData.verify 0 1501 = true := run_join (n:=1499) (m:=2) thru1499 r1499
theorem thru1502 : run proofData.verify 0 1502 = true := run_join (n:=1501) (m:=1) thru1501 r1501
theorem valid : proofData.Valid := ⟨allMasks,thru1502⟩

end FQHEResearch.ChargedB09.Electronic.E1
