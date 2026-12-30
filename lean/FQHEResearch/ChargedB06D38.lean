import FQHEResearch.ChargedB06D38Data
import FQHEResearch.ChargedB06Batch

/-! Verification in bounded batches. Every original derivative row is
checked on the integer basis. The first 1282 rows also witness
the complementary square minor modulo 199. -/

namespace FQHEResearch.ChargedB06.D38

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem columns_ok : columns.check 8 10 38 0 = true := by decide +kernel
theorem rows_ok : targets.check 8 10 37 1 = true := by decide +kernel
theorem bounds_ok : run data.bounds 0 1288 = true := by decide +kernel
theorem free_ok : run data.free 0 6 = true := by decide +kernel
private theorem rows0to80 : run data.fast 0 80 = true := by decide +kernel
private theorem rows80to160 : run data.fast 80 80 = true := by decide +kernel
private theorem first160 : run data.fast 0 160 = true := run_join (n := 80) (m := 80) rows0to80 rows80to160
private theorem rows160to240 : run data.fast 160 80 = true := by decide +kernel
private theorem first240 : run data.fast 0 240 = true := run_join (n := 160) (m := 80) first160 rows160to240
private theorem rows240to320 : run data.fast 240 80 = true := by decide +kernel
private theorem first320 : run data.fast 0 320 = true := run_join (n := 240) (m := 80) first240 rows240to320
private theorem rows320to400 : run data.fast 320 80 = true := by decide +kernel
private theorem first400 : run data.fast 0 400 = true := run_join (n := 320) (m := 80) first320 rows320to400
private theorem rows400to480 : run data.fast 400 80 = true := by decide +kernel
private theorem first480 : run data.fast 0 480 = true := run_join (n := 400) (m := 80) first400 rows400to480
private theorem rows480to560 : run data.fast 480 80 = true := by decide +kernel
private theorem first560 : run data.fast 0 560 = true := run_join (n := 480) (m := 80) first480 rows480to560
private theorem rows560to640 : run data.fast 560 80 = true := by decide +kernel
private theorem first640 : run data.fast 0 640 = true := run_join (n := 560) (m := 80) first560 rows560to640
private theorem rows640to720 : run data.fast 640 80 = true := by decide +kernel
private theorem first720 : run data.fast 0 720 = true := run_join (n := 640) (m := 80) first640 rows640to720
private theorem rows720to800 : run data.fast 720 80 = true := by decide +kernel
private theorem first800 : run data.fast 0 800 = true := run_join (n := 720) (m := 80) first720 rows720to800
private theorem rows800to880 : run data.fast 800 80 = true := by decide +kernel
private theorem first880 : run data.fast 0 880 = true := run_join (n := 800) (m := 80) first800 rows800to880
private theorem rows880to960 : run data.fast 880 80 = true := by decide +kernel
private theorem first960 : run data.fast 0 960 = true := run_join (n := 880) (m := 80) first880 rows880to960
private theorem rows960to1014 : run data.fast 960 54 = true := by decide +kernel
private theorem first1014 : run data.fast 0 1014 = true := run_join (n := 960) (m := 54) first960 rows960to1014
private theorem rows1014to1035 : run data.fast 1014 21 = true := by decide +kernel
private theorem first1035 : run data.fast 0 1035 = true := run_join (n := 1014) (m := 21) first1014 rows1014to1035
private theorem rows1035to1052 : run data.fast 1035 17 = true := by decide +kernel
private theorem first1052 : run data.fast 0 1052 = true := run_join (n := 1035) (m := 17) first1035 rows1035to1052
private theorem rows1052to1072 : run data.fast 1052 20 = true := by decide +kernel
private theorem first1072 : run data.fast 0 1072 = true := run_join (n := 1052) (m := 20) first1052 rows1052to1072
private theorem rows1072to1096 : run data.fast 1072 24 = true := by decide +kernel
private theorem first1096 : run data.fast 0 1096 = true := run_join (n := 1072) (m := 24) first1072 rows1072to1096
private theorem rows1096to1114 : run data.fast 1096 18 = true := by decide +kernel
private theorem first1114 : run data.fast 0 1114 = true := run_join (n := 1096) (m := 18) first1096 rows1096to1114
private theorem rows1114to1128 : run data.fast 1114 14 = true := by decide +kernel
private theorem first1128 : run data.fast 0 1128 = true := run_join (n := 1114) (m := 14) first1114 rows1114to1128
private theorem rows1128to1142 : run data.fast 1128 14 = true := by decide +kernel
private theorem first1142 : run data.fast 0 1142 = true := run_join (n := 1128) (m := 14) first1128 rows1128to1142
private theorem rows1142to1153 : run data.fast 1142 11 = true := by decide +kernel
private theorem first1153 : run data.fast 0 1153 = true := run_join (n := 1142) (m := 11) first1142 rows1142to1153
private theorem rows1153to1162 : run data.fast 1153 9 = true := by decide +kernel
private theorem first1162 : run data.fast 0 1162 = true := run_join (n := 1153) (m := 9) first1153 rows1153to1162
private theorem rows1162to1170 : run data.fast 1162 8 = true := by decide +kernel
private theorem first1170 : run data.fast 0 1170 = true := run_join (n := 1162) (m := 8) first1162 rows1162to1170
private theorem rows1170to1177 : run data.fast 1170 7 = true := by decide +kernel
private theorem first1177 : run data.fast 0 1177 = true := run_join (n := 1170) (m := 7) first1170 rows1170to1177
private theorem rows1177to1185 : run data.fast 1177 8 = true := by decide +kernel
private theorem first1185 : run data.fast 0 1185 = true := run_join (n := 1177) (m := 8) first1177 rows1177to1185
private theorem rows1185to1194 : run data.fast 1185 9 = true := by decide +kernel
private theorem first1194 : run data.fast 0 1194 = true := run_join (n := 1185) (m := 9) first1185 rows1185to1194
private theorem rows1194to1202 : run data.fast 1194 8 = true := by decide +kernel
private theorem first1202 : run data.fast 0 1202 = true := run_join (n := 1194) (m := 8) first1194 rows1194to1202
private theorem rows1202to1210 : run data.fast 1202 8 = true := by decide +kernel
private theorem first1210 : run data.fast 0 1210 = true := run_join (n := 1202) (m := 8) first1202 rows1202to1210
private theorem rows1210to1216 : run data.fast 1210 6 = true := by decide +kernel
private theorem first1216 : run data.fast 0 1216 = true := run_join (n := 1210) (m := 6) first1210 rows1210to1216
private theorem rows1216to1221 : run data.fast 1216 5 = true := by decide +kernel
private theorem first1221 : run data.fast 0 1221 = true := run_join (n := 1216) (m := 5) first1216 rows1216to1221
private theorem rows1221to1227 : run data.fast 1221 6 = true := by decide +kernel
private theorem first1227 : run data.fast 0 1227 = true := run_join (n := 1221) (m := 6) first1221 rows1221to1227
private theorem rows1227to1232 : run data.fast 1227 5 = true := by decide +kernel
private theorem first1232 : run data.fast 0 1232 = true := run_join (n := 1227) (m := 5) first1227 rows1227to1232
private theorem rows1232to1236 : run data.fast 1232 4 = true := by decide +kernel
private theorem first1236 : run data.fast 0 1236 = true := run_join (n := 1232) (m := 4) first1232 rows1232to1236
private theorem rows1236to1241 : run data.fast 1236 5 = true := by decide +kernel
private theorem first1241 : run data.fast 0 1241 = true := run_join (n := 1236) (m := 5) first1236 rows1236to1241
private theorem rows1241to1245 : run data.fast 1241 4 = true := by decide +kernel
private theorem first1245 : run data.fast 0 1245 = true := run_join (n := 1241) (m := 4) first1241 rows1241to1245
private theorem rows1245to1249 : run data.fast 1245 4 = true := by decide +kernel
private theorem first1249 : run data.fast 0 1249 = true := run_join (n := 1245) (m := 4) first1245 rows1245to1249
private theorem rows1249to1255 : run data.fast 1249 6 = true := by decide +kernel
private theorem first1255 : run data.fast 0 1255 = true := run_join (n := 1249) (m := 6) first1249 rows1249to1255
private theorem rows1255to1260 : run data.fast 1255 5 = true := by decide +kernel
private theorem first1260 : run data.fast 0 1260 = true := run_join (n := 1255) (m := 5) first1255 rows1255to1260
private theorem rows1260to1266 : run data.fast 1260 6 = true := by decide +kernel
private theorem first1266 : run data.fast 0 1266 = true := run_join (n := 1260) (m := 6) first1260 rows1260to1266
private theorem rows1266to1271 : run data.fast 1266 5 = true := by decide +kernel
private theorem first1271 : run data.fast 0 1271 = true := run_join (n := 1266) (m := 5) first1266 rows1266to1271
private theorem rows1271to1274 : run data.fast 1271 3 = true := by decide +kernel
private theorem first1274 : run data.fast 0 1274 = true := run_join (n := 1271) (m := 3) first1271 rows1271to1274
private theorem rows1274to1278 : run data.fast 1274 4 = true := by decide +kernel
private theorem first1278 : run data.fast 0 1278 = true := run_join (n := 1274) (m := 4) first1274 rows1274to1278
private theorem rows1278to1309 : run data.fast 1278 31 = true := by decide +kernel
private theorem first1309 : run data.fast 0 1309 = true := run_join (n := 1278) (m := 31) first1278 rows1278to1309

theorem equations : run data.test 0 1309 = true := by rw [← data.fast_eq]; exact first1309

theorem verified : data.Verified :=
  ⟨rfl, by decide, columns_ok, rows_ok, bounds_ok, free_ok, equations⟩

end FQHEResearch.ChargedB06.D38
