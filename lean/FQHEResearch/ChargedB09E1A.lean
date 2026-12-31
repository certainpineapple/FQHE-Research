import FQHEResearch.ChargedB09E1AMask
import FQHEResearch.ChargedB09E1ACheck000
import FQHEResearch.ChargedB09E1ACheck002
import FQHEResearch.ChargedB09E1ACheck004
import FQHEResearch.ChargedB09E1ACheck006
import FQHEResearch.ChargedB09E1ACheck008
import FQHEResearch.ChargedB09E1ACheck010
import FQHEResearch.ChargedB09E1ACheck012
import FQHEResearch.ChargedB09E1ACheck014
import FQHEResearch.ChargedB09E1ACheck016
import FQHEResearch.ChargedB09E1ACheck018
import FQHEResearch.ChargedB09E1ACheck020
import FQHEResearch.ChargedB09E1ACheck022
import FQHEResearch.ChargedB09E1ACheck024
import FQHEResearch.ChargedB09E1ACheck026
import FQHEResearch.ChargedB09E1ACheck028
import FQHEResearch.ChargedB09E1ACheck030
import FQHEResearch.ChargedB09E1ACheck032
import FQHEResearch.ChargedB09E1ACheck034
import FQHEResearch.ChargedB09E1ACheck036
import FQHEResearch.ChargedB09E1ACheck038
import FQHEResearch.ChargedB09E1ACheck040
import FQHEResearch.ChargedB09E1ACheck042

namespace FQHEResearch.ChargedB09.Electronic.E1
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
private theorem r1120 : run proofData.verify 1120 39 = true := Split.r1120
private theorem r1159 : run proofData.verify 1159 20 = true := Split.r1159
private theorem r1179 : run proofData.verify 1179 15 = true := Split.r1179
private theorem r1194 : run proofData.verify 1194 11 = true := Split.r1194
private theorem r1205 : run proofData.verify 1205 12 = true := Split.r1205
private theorem r1217 : run proofData.verify 1217 9 = true := Split.r1217
private theorem r1226 : run proofData.verify 1226 8 = true := Split.r1226
private theorem r1234 : run proofData.verify 1234 8 = true := Split.r1234
private theorem r1242 : run proofData.verify 1242 14 = true := Split.r1242
private theorem r1256 : run proofData.verify 1256 10 = true := Split.r1256
private theorem r1266 : run proofData.verify 1266 11 = true := Split.r1266
private theorem r1277 : run proofData.verify 1277 17 = true := Split.r1277
private theorem r1294 : run proofData.verify 1294 11 = true := Split.r1294
private theorem r1305 : run proofData.verify 1305 11 = true := Split.r1305
private theorem r1316 : run proofData.verify 1316 8 = true := Split.r1316
private theorem r1324 : run proofData.verify 1324 6 = true := Split.r1324
private theorem r1330 : run proofData.verify 1330 5 = true := Split.r1330
private theorem r1335 : run proofData.verify 1335 7 = true := Split.r1335
private theorem r1342 : run proofData.verify 1342 6 = true := Split.r1342
private theorem r1348 : run proofData.verify 1348 6 = true := Split.r1348
private theorem r1354 : run proofData.verify 1354 4 = true := Split.r1354
private theorem r1358 : run proofData.verify 1358 3 = true := Split.r1358
private theorem r1361 : run proofData.verify 1361 4 = true := Split.r1361
private theorem r1365 : run proofData.verify 1365 3 = true := Split.r1365
private theorem r1368 : run proofData.verify 1368 4 = true := Split.r1368
private theorem r1372 : run proofData.verify 1372 3 = true := Split.r1372
private theorem r1375 : run proofData.verify 1375 3 = true := Split.r1375
private theorem r1378 : run proofData.verify 1378 3 = true := Split.r1378
private theorem r1381 : run proofData.verify 1381 3 = true := Split.r1381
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
theorem thru1159 : run proofData.verify 0 1159 = true := run_join (n:=1120) (m:=39) thru1120 r1120
theorem thru1179 : run proofData.verify 0 1179 = true := run_join (n:=1159) (m:=20) thru1159 r1159
theorem thru1194 : run proofData.verify 0 1194 = true := run_join (n:=1179) (m:=15) thru1179 r1179
theorem thru1205 : run proofData.verify 0 1205 = true := run_join (n:=1194) (m:=11) thru1194 r1194
theorem thru1217 : run proofData.verify 0 1217 = true := run_join (n:=1205) (m:=12) thru1205 r1205
theorem thru1226 : run proofData.verify 0 1226 = true := run_join (n:=1217) (m:=9) thru1217 r1217
theorem thru1234 : run proofData.verify 0 1234 = true := run_join (n:=1226) (m:=8) thru1226 r1226
theorem thru1242 : run proofData.verify 0 1242 = true := run_join (n:=1234) (m:=8) thru1234 r1234
theorem thru1256 : run proofData.verify 0 1256 = true := run_join (n:=1242) (m:=14) thru1242 r1242
theorem thru1266 : run proofData.verify 0 1266 = true := run_join (n:=1256) (m:=10) thru1256 r1256
theorem thru1277 : run proofData.verify 0 1277 = true := run_join (n:=1266) (m:=11) thru1266 r1266
theorem thru1294 : run proofData.verify 0 1294 = true := run_join (n:=1277) (m:=17) thru1277 r1277
theorem thru1305 : run proofData.verify 0 1305 = true := run_join (n:=1294) (m:=11) thru1294 r1294
theorem thru1316 : run proofData.verify 0 1316 = true := run_join (n:=1305) (m:=11) thru1305 r1305
theorem thru1324 : run proofData.verify 0 1324 = true := run_join (n:=1316) (m:=8) thru1316 r1316
theorem thru1330 : run proofData.verify 0 1330 = true := run_join (n:=1324) (m:=6) thru1324 r1324
theorem thru1335 : run proofData.verify 0 1335 = true := run_join (n:=1330) (m:=5) thru1330 r1330
theorem thru1342 : run proofData.verify 0 1342 = true := run_join (n:=1335) (m:=7) thru1335 r1335
theorem thru1348 : run proofData.verify 0 1348 = true := run_join (n:=1342) (m:=6) thru1342 r1342
theorem thru1354 : run proofData.verify 0 1354 = true := run_join (n:=1348) (m:=6) thru1348 r1348
theorem thru1358 : run proofData.verify 0 1358 = true := run_join (n:=1354) (m:=4) thru1354 r1354
theorem thru1361 : run proofData.verify 0 1361 = true := run_join (n:=1358) (m:=3) thru1358 r1358
theorem thru1365 : run proofData.verify 0 1365 = true := run_join (n:=1361) (m:=4) thru1361 r1361
theorem thru1368 : run proofData.verify 0 1368 = true := run_join (n:=1365) (m:=3) thru1365 r1365
theorem thru1372 : run proofData.verify 0 1372 = true := run_join (n:=1368) (m:=4) thru1368 r1368
theorem thru1375 : run proofData.verify 0 1375 = true := run_join (n:=1372) (m:=3) thru1372 r1372
theorem thru1378 : run proofData.verify 0 1378 = true := run_join (n:=1375) (m:=3) thru1375 r1375
theorem thru1381 : run proofData.verify 0 1381 = true := run_join (n:=1378) (m:=3) thru1378 r1378
theorem thru1384 : run proofData.verify 0 1384 = true := run_join (n:=1381) (m:=3) thru1381 r1381

end FQHEResearch.ChargedB09.Electronic.E1
