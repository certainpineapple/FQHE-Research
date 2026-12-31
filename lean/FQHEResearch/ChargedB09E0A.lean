import FQHEResearch.ChargedB09E0AMask
import FQHEResearch.ChargedB09E0ACheck000
import FQHEResearch.ChargedB09E0ACheck002
import FQHEResearch.ChargedB09E0ACheck004
import FQHEResearch.ChargedB09E0ACheck006
import FQHEResearch.ChargedB09E0ACheck008
import FQHEResearch.ChargedB09E0ACheck010
import FQHEResearch.ChargedB09E0ACheck012
import FQHEResearch.ChargedB09E0ACheck014
import FQHEResearch.ChargedB09E0ACheck016
import FQHEResearch.ChargedB09E0ACheck018
import FQHEResearch.ChargedB09E0ACheck020
import FQHEResearch.ChargedB09E0ACheck022
import FQHEResearch.ChargedB09E0ACheck024
import FQHEResearch.ChargedB09E0ACheck026
import FQHEResearch.ChargedB09E0ACheck028
import FQHEResearch.ChargedB09E0ACheck030
import FQHEResearch.ChargedB09E0ACheck032
import FQHEResearch.ChargedB09E0ACheck034
import FQHEResearch.ChargedB09E0ACheck036
import FQHEResearch.ChargedB09E0ACheck038
import FQHEResearch.ChargedB09E0ACheck040
import FQHEResearch.ChargedB09E0ACheck042

namespace FQHEResearch.ChargedB09.Electronic.E0
open ChargedB06

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem thru80 : run proofData.verify 0 80 = true := Split.thru80
private theorem r80 : run proofData.verify 80 80 = true := Split.r80
private theorem r160 : run proofData.verify 160 80 = true := Split.r160
private theorem r240 : run proofData.verify 240 80 = true := Split.r240
private theorem r320 : run proofData.verify 320 80 = true := Split.r320
private theorem r400 : run proofData.verify 400 80 = true := Split.r400
private theorem r480 : run proofData.verify 480 80 = true := Split.r480
private theorem r560 : run proofData.verify 560 80 = true := Split.r560
private theorem r640 : run proofData.verify 640 80 = true := Split.r640
private theorem r720 : run proofData.verify 720 80 = true := Split.r720
private theorem r800 : run proofData.verify 800 80 = true := Split.r800
private theorem r880 : run proofData.verify 880 80 = true := Split.r880
private theorem r960 : run proofData.verify 960 80 = true := Split.r960
private theorem r1040 : run proofData.verify 1040 80 = true := Split.r1040
private theorem r1120 : run proofData.verify 1120 59 = true := Split.r1120
private theorem r1179 : run proofData.verify 1179 25 = true := Split.r1179
private theorem r1204 : run proofData.verify 1204 12 = true := Split.r1204
private theorem r1216 : run proofData.verify 1216 9 = true := Split.r1216
private theorem r1225 : run proofData.verify 1225 8 = true := Split.r1225
private theorem r1233 : run proofData.verify 1233 8 = true := Split.r1233
private theorem r1241 : run proofData.verify 1241 6 = true := Split.r1241
private theorem r1247 : run proofData.verify 1247 8 = true := Split.r1247
private theorem r1255 : run proofData.verify 1255 9 = true := Split.r1255
private theorem r1264 : run proofData.verify 1264 13 = true := Split.r1264
private theorem r1277 : run proofData.verify 1277 13 = true := Split.r1277
private theorem r1290 : run proofData.verify 1290 9 = true := Split.r1290
private theorem r1299 : run proofData.verify 1299 10 = true := Split.r1299
private theorem r1309 : run proofData.verify 1309 10 = true := Split.r1309
private theorem r1319 : run proofData.verify 1319 8 = true := Split.r1319
private theorem r1327 : run proofData.verify 1327 7 = true := Split.r1327
private theorem r1334 : run proofData.verify 1334 6 = true := Split.r1334
private theorem r1340 : run proofData.verify 1340 5 = true := Split.r1340
private theorem r1345 : run proofData.verify 1345 4 = true := Split.r1345
private theorem r1349 : run proofData.verify 1349 4 = true := Split.r1349
private theorem r1353 : run proofData.verify 1353 4 = true := Split.r1353
private theorem r1357 : run proofData.verify 1357 4 = true := Split.r1357
private theorem r1361 : run proofData.verify 1361 4 = true := Split.r1361
private theorem r1365 : run proofData.verify 1365 4 = true := Split.r1365
private theorem r1369 : run proofData.verify 1369 4 = true := Split.r1369
private theorem r1373 : run proofData.verify 1373 3 = true := Split.r1373
private theorem r1376 : run proofData.verify 1376 4 = true := Split.r1376
private theorem r1380 : run proofData.verify 1380 3 = true := Split.r1380
private theorem r1383 : run proofData.verify 1383 3 = true := Split.r1383
theorem thru160 : run proofData.verify 0 160 = true := run_join (n:=80) (m:=80) thru80 r80
theorem thru240 : run proofData.verify 0 240 = true := run_join (n:=160) (m:=80) thru160 r160
theorem thru320 : run proofData.verify 0 320 = true := run_join (n:=240) (m:=80) thru240 r240
theorem thru400 : run proofData.verify 0 400 = true := run_join (n:=320) (m:=80) thru320 r320
theorem thru480 : run proofData.verify 0 480 = true := run_join (n:=400) (m:=80) thru400 r400
theorem thru560 : run proofData.verify 0 560 = true := run_join (n:=480) (m:=80) thru480 r480
theorem thru640 : run proofData.verify 0 640 = true := run_join (n:=560) (m:=80) thru560 r560
theorem thru720 : run proofData.verify 0 720 = true := run_join (n:=640) (m:=80) thru640 r640
theorem thru800 : run proofData.verify 0 800 = true := run_join (n:=720) (m:=80) thru720 r720
theorem thru880 : run proofData.verify 0 880 = true := run_join (n:=800) (m:=80) thru800 r800
theorem thru960 : run proofData.verify 0 960 = true := run_join (n:=880) (m:=80) thru880 r880
theorem thru1040 : run proofData.verify 0 1040 = true := run_join (n:=960) (m:=80) thru960 r960
theorem thru1120 : run proofData.verify 0 1120 = true := run_join (n:=1040) (m:=80) thru1040 r1040
theorem thru1179 : run proofData.verify 0 1179 = true := run_join (n:=1120) (m:=59) thru1120 r1120
theorem thru1204 : run proofData.verify 0 1204 = true := run_join (n:=1179) (m:=25) thru1179 r1179
theorem thru1216 : run proofData.verify 0 1216 = true := run_join (n:=1204) (m:=12) thru1204 r1204
theorem thru1225 : run proofData.verify 0 1225 = true := run_join (n:=1216) (m:=9) thru1216 r1216
theorem thru1233 : run proofData.verify 0 1233 = true := run_join (n:=1225) (m:=8) thru1225 r1225
theorem thru1241 : run proofData.verify 0 1241 = true := run_join (n:=1233) (m:=8) thru1233 r1233
theorem thru1247 : run proofData.verify 0 1247 = true := run_join (n:=1241) (m:=6) thru1241 r1241
theorem thru1255 : run proofData.verify 0 1255 = true := run_join (n:=1247) (m:=8) thru1247 r1247
theorem thru1264 : run proofData.verify 0 1264 = true := run_join (n:=1255) (m:=9) thru1255 r1255
theorem thru1277 : run proofData.verify 0 1277 = true := run_join (n:=1264) (m:=13) thru1264 r1264
theorem thru1290 : run proofData.verify 0 1290 = true := run_join (n:=1277) (m:=13) thru1277 r1277
theorem thru1299 : run proofData.verify 0 1299 = true := run_join (n:=1290) (m:=9) thru1290 r1290
theorem thru1309 : run proofData.verify 0 1309 = true := run_join (n:=1299) (m:=10) thru1299 r1299
theorem thru1319 : run proofData.verify 0 1319 = true := run_join (n:=1309) (m:=10) thru1309 r1309
theorem thru1327 : run proofData.verify 0 1327 = true := run_join (n:=1319) (m:=8) thru1319 r1319
theorem thru1334 : run proofData.verify 0 1334 = true := run_join (n:=1327) (m:=7) thru1327 r1327
theorem thru1340 : run proofData.verify 0 1340 = true := run_join (n:=1334) (m:=6) thru1334 r1334
theorem thru1345 : run proofData.verify 0 1345 = true := run_join (n:=1340) (m:=5) thru1340 r1340
theorem thru1349 : run proofData.verify 0 1349 = true := run_join (n:=1345) (m:=4) thru1345 r1345
theorem thru1353 : run proofData.verify 0 1353 = true := run_join (n:=1349) (m:=4) thru1349 r1349
theorem thru1357 : run proofData.verify 0 1357 = true := run_join (n:=1353) (m:=4) thru1353 r1353
theorem thru1361 : run proofData.verify 0 1361 = true := run_join (n:=1357) (m:=4) thru1357 r1357
theorem thru1365 : run proofData.verify 0 1365 = true := run_join (n:=1361) (m:=4) thru1361 r1361
theorem thru1369 : run proofData.verify 0 1369 = true := run_join (n:=1365) (m:=4) thru1365 r1365
theorem thru1373 : run proofData.verify 0 1373 = true := run_join (n:=1369) (m:=4) thru1369 r1369
theorem thru1376 : run proofData.verify 0 1376 = true := run_join (n:=1373) (m:=3) thru1373 r1373
theorem thru1380 : run proofData.verify 0 1380 = true := run_join (n:=1376) (m:=4) thru1376 r1376
theorem thru1383 : run proofData.verify 0 1383 = true := run_join (n:=1380) (m:=3) thru1380 r1380
theorem thru1386 : run proofData.verify 0 1386 = true := run_join (n:=1383) (m:=3) thru1383 r1383

end FQHEResearch.ChargedB09.Electronic.E0
