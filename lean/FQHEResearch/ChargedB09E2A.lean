import FQHEResearch.ChargedB09E2Data

/-! Bounded batches of electronic elimination at spin 2. -/

namespace FQHEResearch.ChargedB09.Electronic.E2
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem allMasks : seen labels 1492 = masks 18 8 66 := by decide +kernel

theorem thru80 : run proofData.verify 0 80 = true := by decide +kernel
private theorem r80 : run proofData.verify 80 80 = true := by decide +kernel
theorem thru160 : run proofData.verify 0 160 = true := run_join (n:=80) (m:=80) thru80 r80
private theorem r160 : run proofData.verify 160 80 = true := by decide +kernel
theorem thru240 : run proofData.verify 0 240 = true := run_join (n:=160) (m:=80) thru160 r160
private theorem r240 : run proofData.verify 240 80 = true := by decide +kernel
theorem thru320 : run proofData.verify 0 320 = true := run_join (n:=240) (m:=80) thru240 r240
private theorem r320 : run proofData.verify 320 80 = true := by decide +kernel
theorem thru400 : run proofData.verify 0 400 = true := run_join (n:=320) (m:=80) thru320 r320
private theorem r400 : run proofData.verify 400 80 = true := by decide +kernel
theorem thru480 : run proofData.verify 0 480 = true := run_join (n:=400) (m:=80) thru400 r400
private theorem r480 : run proofData.verify 480 80 = true := by decide +kernel
theorem thru560 : run proofData.verify 0 560 = true := run_join (n:=480) (m:=80) thru480 r480
private theorem r560 : run proofData.verify 560 80 = true := by decide +kernel
theorem thru640 : run proofData.verify 0 640 = true := run_join (n:=560) (m:=80) thru560 r560
private theorem r640 : run proofData.verify 640 80 = true := by decide +kernel
theorem thru720 : run proofData.verify 0 720 = true := run_join (n:=640) (m:=80) thru640 r640
private theorem r720 : run proofData.verify 720 80 = true := by decide +kernel
theorem thru800 : run proofData.verify 0 800 = true := run_join (n:=720) (m:=80) thru720 r720
private theorem r800 : run proofData.verify 800 80 = true := by decide +kernel
theorem thru880 : run proofData.verify 0 880 = true := run_join (n:=800) (m:=80) thru800 r800
private theorem r880 : run proofData.verify 880 80 = true := by decide +kernel
theorem thru960 : run proofData.verify 0 960 = true := run_join (n:=880) (m:=80) thru880 r880
private theorem r960 : run proofData.verify 960 80 = true := by decide +kernel
theorem thru1040 : run proofData.verify 0 1040 = true := run_join (n:=960) (m:=80) thru960 r960
private theorem r1040 : run proofData.verify 1040 80 = true := by decide +kernel
theorem thru1120 : run proofData.verify 0 1120 = true := run_join (n:=1040) (m:=80) thru1040 r1040
private theorem r1120 : run proofData.verify 1120 48 = true := by decide +kernel
theorem thru1168 : run proofData.verify 0 1168 = true := run_join (n:=1120) (m:=48) thru1120 r1120
private theorem r1168 : run proofData.verify 1168 22 = true := by decide +kernel
theorem thru1190 : run proofData.verify 0 1190 = true := run_join (n:=1168) (m:=22) thru1168 r1168
private theorem r1190 : run proofData.verify 1190 22 = true := by decide +kernel
theorem thru1212 : run proofData.verify 0 1212 = true := run_join (n:=1190) (m:=22) thru1190 r1190
private theorem r1212 : run proofData.verify 1212 29 = true := by decide +kernel
theorem thru1241 : run proofData.verify 0 1241 = true := run_join (n:=1212) (m:=29) thru1212 r1212
private theorem r1241 : run proofData.verify 1241 25 = true := by decide +kernel
theorem thru1266 : run proofData.verify 0 1266 = true := run_join (n:=1241) (m:=25) thru1241 r1241
private theorem r1266 : run proofData.verify 1266 22 = true := by decide +kernel
theorem thru1288 : run proofData.verify 0 1288 = true := run_join (n:=1266) (m:=22) thru1266 r1266
private theorem r1288 : run proofData.verify 1288 14 = true := by decide +kernel
theorem thru1302 : run proofData.verify 0 1302 = true := run_join (n:=1288) (m:=14) thru1288 r1288
private theorem r1302 : run proofData.verify 1302 13 = true := by decide +kernel
theorem thru1315 : run proofData.verify 0 1315 = true := run_join (n:=1302) (m:=13) thru1302 r1302
private theorem r1315 : run proofData.verify 1315 9 = true := by decide +kernel
theorem thru1324 : run proofData.verify 0 1324 = true := run_join (n:=1315) (m:=9) thru1315 r1315
private theorem r1324 : run proofData.verify 1324 7 = true := by decide +kernel
theorem thru1331 : run proofData.verify 0 1331 = true := run_join (n:=1324) (m:=7) thru1324 r1324
private theorem r1331 : run proofData.verify 1331 9 = true := by decide +kernel
theorem thru1340 : run proofData.verify 0 1340 = true := run_join (n:=1331) (m:=9) thru1331 r1331
private theorem r1340 : run proofData.verify 1340 7 = true := by decide +kernel
theorem thru1347 : run proofData.verify 0 1347 = true := run_join (n:=1340) (m:=7) thru1340 r1340
private theorem r1347 : run proofData.verify 1347 6 = true := by decide +kernel
theorem thru1353 : run proofData.verify 0 1353 = true := run_join (n:=1347) (m:=6) thru1347 r1347
private theorem r1353 : run proofData.verify 1353 7 = true := by decide +kernel
theorem thru1360 : run proofData.verify 0 1360 = true := run_join (n:=1353) (m:=7) thru1353 r1353
private theorem r1360 : run proofData.verify 1360 5 = true := by decide +kernel
theorem thru1365 : run proofData.verify 0 1365 = true := run_join (n:=1360) (m:=5) thru1360 r1360
private theorem r1365 : run proofData.verify 1365 5 = true := by decide +kernel
theorem thru1370 : run proofData.verify 0 1370 = true := run_join (n:=1365) (m:=5) thru1365 r1365
private theorem r1370 : run proofData.verify 1370 4 = true := by decide +kernel
theorem thru1374 : run proofData.verify 0 1374 = true := run_join (n:=1370) (m:=4) thru1370 r1370
private theorem r1374 : run proofData.verify 1374 5 = true := by decide +kernel
theorem thru1379 : run proofData.verify 0 1379 = true := run_join (n:=1374) (m:=5) thru1374 r1374
private theorem r1379 : run proofData.verify 1379 4 = true := by decide +kernel
theorem thru1383 : run proofData.verify 0 1383 = true := run_join (n:=1379) (m:=4) thru1379 r1379
private theorem r1383 : run proofData.verify 1383 4 = true := by decide +kernel
theorem thru1387 : run proofData.verify 0 1387 = true := run_join (n:=1383) (m:=4) thru1383 r1383
private theorem r1387 : run proofData.verify 1387 4 = true := by decide +kernel
theorem thru1391 : run proofData.verify 0 1391 = true := run_join (n:=1387) (m:=4) thru1387 r1387
private theorem r1391 : run proofData.verify 1391 3 = true := by decide +kernel
theorem thru1394 : run proofData.verify 0 1394 = true := run_join (n:=1391) (m:=3) thru1391 r1391
private theorem r1394 : run proofData.verify 1394 4 = true := by decide +kernel
theorem thru1398 : run proofData.verify 0 1398 = true := run_join (n:=1394) (m:=4) thru1394 r1394
private theorem r1398 : run proofData.verify 1398 4 = true := by decide +kernel
theorem thru1402 : run proofData.verify 0 1402 = true := run_join (n:=1398) (m:=4) thru1398 r1398
private theorem r1402 : run proofData.verify 1402 4 = true := by decide +kernel
theorem thru1406 : run proofData.verify 0 1406 = true := run_join (n:=1402) (m:=4) thru1402 r1402
private theorem r1406 : run proofData.verify 1406 4 = true := by decide +kernel
theorem thru1410 : run proofData.verify 0 1410 = true := run_join (n:=1406) (m:=4) thru1406 r1406
private theorem r1410 : run proofData.verify 1410 4 = true := by decide +kernel
theorem thru1414 : run proofData.verify 0 1414 = true := run_join (n:=1410) (m:=4) thru1410 r1410
private theorem r1414 : run proofData.verify 1414 4 = true := by decide +kernel
theorem thru1418 : run proofData.verify 0 1418 = true := run_join (n:=1414) (m:=4) thru1414 r1414
private theorem r1418 : run proofData.verify 1418 4 = true := by decide +kernel
theorem thru1422 : run proofData.verify 0 1422 = true := run_join (n:=1418) (m:=4) thru1418 r1418
end FQHEResearch.ChargedB09.Electronic.E2
