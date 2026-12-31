import FQHEResearch.StaticD06Comparison

/-! Integer solutions of the single and joint systems at p = 3, 5, 6.
The two searches check every allowed pair in the window independently. -/

namespace FQHEResearch.StaticD06

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

private def s3 : Singles
  | 0 => [4,7,5,1]
  | 2 => [0,3,1,0]
  | _ => []

private def t3 : Joints
  | 0, 0 => [1088,722,258,40,258,174,34,40,34,7]
  | 0, 2 => [97056,73256,11668,-2917,52016,8644,-2161,10396,1736,-434]
  | 2, 2 => [0,9,3,0,3,1,0,0,0,0]
  | _, _ => []

theorem window_3_0 : WindowMax 3 0 0 0 (920 / 2527) := by
  have h : Search 3 0 0 0 920 2527 s3 t3 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s3 t3 h

theorem window_3_1 : WindowMax 3 1 0 2 (5834 / 64099) := by
  have h : Search 3 1 0 2 5834 64099 s3 t3 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s3 t3 h

private def s5 : Singles
  | 0 => [12,17,7,1]
  | 2 => [16,85,51,6]
  | 4 => [0,5,1,0]
  | _ => []

private def t5 : Joints
  | 0, 0 => [52608,33202,8786,944,8786,3478,478,944,478,73]
  | 0, 2 => [1330571440,502347960,175179222,13934457,168643206,81224316,8374671,21766705,12108237,1360797]
  | 0, 4 => [8455104,464746,34340,-8585,190454,15052,-3763,27170,2188,-547]
  | 2, 2 => [220672,134347,72825,8160,72825,43263,5058,8160,5058,603]
  | 2, 4 => [35124480,7204322,570628,-142657,4319886,345084,-86271,508116,40704,-10176]
  | 4, 4 => [0,25,5,0,5,1,0,0,0,0]
  | _, _ => []

theorem window_5_0 : WindowMax 5 0 0 2 (32925919 / 62793495) := by
  have h : Search 5 0 0 2 32925919 62793495 s5 t5 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s5 t5 h

theorem window_5_1 : WindowMax 5 1 0 2 (32925919 / 62793495) := by
  have h : Search 5 1 0 2 32925919 62793495 s5 t5 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s5 t5 h

private def s6 : Singles
  | 1 => [8,14,8,1]
  | 3 => [16,110,52,5]
  | 5 => [0,6,1,0]
  | _ => []

private def t6 : Joints
  | 1, 1 => [3424,1956,790,80,790,436,53,80,53,7]
  | 1, 3 => [91660592768,15976951324,4550954108,277111810,8171938626,2903717502,222725115,965843544,380028492,31763520]
  | 1, 5 => [65078400,899964,49096,-12274,512112,30208,-7552,63906,3884,-971]
  | 3, 3 => [398208,113308,51440,4830,51440,24208,2320,4830,2320,225]
  | 3, 5 => [107827200,5826208,351392,-87848,2753584,166736,-41684,264740,16060,-4015]
  | 5, 5 => [0,36,6,0,6,1,0,0,0,0]
  | _, _ => []

theorem window_6_0 : WindowMax 6 0 1 1 (2080 / 3423) := by
  have h : Search 6 0 1 1 2080 3423 s6 t6 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s6 t6 h

theorem window_6_1 : WindowMax 6 1 1 3 (554376799744 / 1537781564935) := by
  have h : Search 6 1 1 3 554376799744 1537781564935 s6 t6 := by decide +kernel
  simpa only [Int.cast_ofNat] using search_correct s6 t6 h

end FQHEResearch.StaticD06
