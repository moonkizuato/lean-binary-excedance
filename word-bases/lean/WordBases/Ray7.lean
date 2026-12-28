module
public import WordBases.Rays

/-! Explicit integer inverse certificates in arity 7.
Reproducible with checks/generate_rays.py. The kernel checks each matrix product. -/
@[expose] public section
namespace WordBases
namespace Rays
open Multiplicity

private def model7_0 : Model 6 :=
  ⟨6,55,![2,63,95,5,27,30],![1,4,5,6,0,2,3]⟩

private def left7_0 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![60,35,480,-360,-110,-140,36],
      ![-30,-17,-240,180,55,70,-18],
      ![45,25,360,-270,-82,-105,27],
      ![-113,-62,-904,678,205,264,-68],
      ![397,216,3176,-2382,-718,-929,240],
      ![-1790,-968,-14318,10739,3230,4195,-1088],
      ![9845,5299,78719,-59049,-17733,-23100,6019]]

private def right7_0 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![60,215,3000,-1980,-650,-860,216],
      ![-30,-107,-1500,990,325,430,-108],
      ![45,160,2250,-1485,-487,-645,162],
      ![-113,-401,-5650,3729,1222,1620,-407],
      ![397,1407,19850,-13101,-4291,-5693,1431],
      ![-1790,-6338,-89498,59069,19340,25675,-6458],
      ![9845,34834,492209,-324864,-106338,-141240,35554]]

set_option maxHeartbeats 8000000 in
private theorem seed7_0 : (fiber ![1,2,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_0) ?_ left7_0 right7_0 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_1 : Model 6 :=
  ⟨3,6,![1,63,95,126,11,15],![1,0,5,6,2,3,4]⟩

private def left7_1 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![7,28,280,-168,8,126,-280],
      ![-7,-27,-280,168,-8,-126,280],
      ![12,47,490,-294,14,221,-490],
      ![-31,-124,-1295,777,-37,-585,1295],
      ![108,442,4620,-2772,132,2089,-4619],
      ![-475,-1991,-20823,12494,-595,-9420,20810],
      ![2527,10857,113604,-68166,3247,51401,-113470]]

private def right7_1 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![7,175,1750,-1050,50,819,-1750],
      ![-7,-174,-1750,1050,-50,-819,1750],
      ![12,299,3010,-1806,86,1409,-3010],
      ![-31,-775,-7805,4683,-223,-3654,7805],
      ![108,2710,27300,-16380,780,12781,-27299],
      ![-475,-11966,-120573,72344,-3445,-56445,120560],
      ![2527,63924,644274,-386568,18409,301574,-644140]]

set_option maxHeartbeats 8000000 in
private theorem seed7_1 : (fiber ![1,3,3,4,6,6,6]).Infinite := by
  refine certified (a := model7_1) ?_ left7_1 right7_1 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_2 : Model 6 :=
  ⟨6,62,![2,63,95,7,15,29],![1,4,5,6,0,2,3]⟩

private def left7_2 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![8,7,280,-168,28,-112,-42],
      ![-4,-3,-140,84,-14,56,21],
      ![5,3,175,-105,19,-71,-26],
      ![-10,-4,-350,210,-43,146,51],
      ![27,3,945,-567,137,-412,-133],
      ![-89,31,-3113,1868,-564,1456,411],
      ![328,-392,11439,-6867,2849,-6041,-1316]]

private def right7_2 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![8,55,1408,-816,52,-448,-258],
      ![-4,-27,-704,408,-26,224,129],
      ![5,33,880,-510,34,-281,-161],
      ![-10,-64,-1760,1020,-73,566,321],
      ![27,165,4752,-2754,218,-1546,-862],
      ![-89,-503,-15662,9077,-831,5194,2814],
      ![328,1576,57687,-33435,3833,-19817,-10172]]

set_option maxHeartbeats 8000000 in
private theorem seed7_2 : (fiber ![1,3,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_2) ?_ left7_2 right7_2 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_3 : Model 6 :=
  ⟨6,62,![2,63,95,15,23,29],![1,4,5,6,0,2,3]⟩

private def left7_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![8,7,280,-168,-56,-28,-42],
      ![-4,-3,-140,84,28,14,21],
      ![5,3,175,-105,-33,-19,-26],
      ![-10,-4,-350,210,60,43,51],
      ![27,3,945,-567,-138,-137,-133],
      ![-89,31,-3113,1868,328,564,411],
      ![328,-392,11439,-6867,-343,-2849,-1316]]

private def right7_3 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![8,55,1408,-816,-344,-52,-258],
      ![-4,-27,-704,408,172,26,129],
      ![5,33,880,-510,-213,-34,-161],
      ![-10,-64,-1760,1020,420,73,321],
      ![27,165,4752,-2754,-1110,-218,-862],
      ![-89,-503,-15662,9077,3532,831,2814],
      ![328,1576,57687,-33435,-12151,-3833,-10172]]

set_option maxHeartbeats 8000000 in
private theorem seed7_3 : (fiber ![1,4,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_3) ?_ left7_3 right7_3 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_4 : Model 6 :=
  ⟨3,5,![63,95,123,6,14,15],![4,0,5,6,1,2,3]⟩

private def left7_4 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-18,90,-60,6,22,21,-60],
      ![7,-45,30,-3,-10,-9,30],
      ![-8,60,-40,4,13,11,-40],
      ![16,-135,90,-9,-29,-23,90],
      ![-47,435,-290,29,93,69,-289],
      ![186,-1843,1229,-123,-392,-272,1215],
      ![-941,9739,-6499,652,2057,1337,-6345]]

private def right7_4 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-18,900,-600,60,130,129,-600],
      ![7,-360,240,-24,-52,-51,240],
      ![-8,420,-280,28,61,59,-280],
      ![16,-855,570,-57,-125,-119,570],
      ![-47,2550,-1700,170,375,351,-1699],
      ![186,-10213,6809,-681,-1508,-1388,6795],
      ![-941,52084,-34729,3475,7703,6983,-34575]]

set_option maxHeartbeats 8000000 in
private theorem seed7_4 : (fiber ![2,3,3,4,6,6,6]).Infinite := by
  refine certified (a := model7_4) ?_ left7_4 right7_4 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_5 : Model 6 :=
  ⟨6,55,![63,95,3,14,29,54],![3,4,5,6,0,1,2]⟩

private def left7_5 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-108,-864,648,-54,447,-132,64],
      ![74,592,-444,38,-307,91,-44],
      ![-114,-912,684,-59,474,-141,68],
      ![281,2248,-1686,146,-1170,349,-168],
      ![-960,-7680,5760,-500,4001,-1196,575],
      ![4209,33674,-25255,2196,-17555,5256,-2525],
      ![-22579,-180673,135495,-11797,94235,-28246,13565]]

private def right7_5 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-108,-5400,3564,-378,2715,-780,388],
      ![74,3700,-2442,260,-1861,535,-266],
      ![-114,-5700,3762,-401,2868,-825,410],
      ![281,14050,-9273,989,-7071,2035,-1011],
      ![-960,-48000,31680,-3380,24161,-6956,3455],
      ![4209,210452,-138898,14823,-105944,30510,-15152],
      ![-22579,-1128991,745128,-79534,568394,-163720,81302]]

set_option maxHeartbeats 8000000 in
private theorem seed7_5 : (fiber ![2,3,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_5) ?_ left7_5 right7_5 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_6 : Model 6 :=
  ⟨6,62,![63,95,5,23,27,30],![3,4,5,6,0,1,2]⟩

private def left7_6 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![15,525,-315,-35,-70,-105,-14],
      ![-9,-315,189,22,40,65,8],
      ![15,525,-315,-37,-65,-110,-13],
      ![-40,-1400,840,99,171,296,34],
      ![146,5110,-3066,-362,-619,-1087,-122],
      ![-676,-23658,14195,1678,2850,5055,556],
      ![3793,132714,-79632,-9422,-15925,-28455,-3073]]

private def right7_6 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![15,2640,-1530,-170,-295,-555,-104],
      ![-9,-1584,918,103,175,335,62],
      ![15,2640,-1530,-172,-290,-560,-103],
      ![-40,-7040,4080,459,771,1496,274],
      ![146,25696,-14892,-1676,-2809,-5467,-998],
      ![-676,-118974,68951,7762,12990,25335,4612],
      ![3793,667527,-386865,-43559,-72820,-142245,-25831]]

set_option maxHeartbeats 8000000 in
private theorem seed7_6 : (fiber ![2,4,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_6) ?_ left7_6 right7_6 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_7 : Model 6 :=
  ⟨3,5,![63,95,123,14,22,15],![0,4,5,6,1,2,3]⟩

private def left7_7 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-18,90,-60,6,65,-22,-60],
      ![7,-45,30,-3,-29,10,30],
      ![-8,60,-40,4,37,-13,-40],
      ![16,-135,90,-9,-81,29,90],
      ![-47,435,-290,29,255,-93,-289],
      ![186,-1843,1229,-123,-1056,392,1215],
      ![-941,9739,-6499,652,5451,-2057,-6345]]

private def right7_7 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-18,900,-600,60,389,-130,-600],
      ![7,-360,240,-24,-155,52,240],
      ![-8,420,-280,28,181,-61,-280],
      ![16,-855,570,-57,-369,125,570],
      ![-47,2550,-1700,170,1101,-375,-1699],
      ![186,-10213,6809,-681,-4404,1508,6795],
      ![-941,52084,-34729,3475,22389,-7703,-34575]]

set_option maxHeartbeats 8000000 in
private theorem seed7_7 : (fiber ![3,3,3,4,6,6,6]).Infinite := by
  refine certified (a := model7_7) ?_ left7_7 right7_7 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_8 : Model 6 :=
  ⟨6,59,![63,95,13,14,23,30],![3,4,5,6,0,1,2]⟩

private def left7_8 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-10,-150,100,20,15,10,16],
      ![7,105,-70,-13,-9,-10,-10],
      ![-10,-150,100,19,12,15,14],
      ![23,345,-230,-45,-26,-35,-32],
      ![-74,-1110,740,149,79,113,103],
      ![308,4622,-3081,-637,-311,-470,-431],
      ![-1579,-23726,15811,3347,1511,2405,2231]]

private def right7_8 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-10,-840,520,80,75,100,76],
      ![7,588,-364,-55,-51,-73,-52],
      ![-10,-840,520,79,72,105,74],
      ![23,1932,-1196,-183,-164,-242,-170],
      ![-74,-6216,3848,593,523,779,547],
      ![308,25874,-16017,-2485,-2159,-3242,-2279],
      ![-1579,-132677,82129,12821,10985,16616,11705]]

set_option maxHeartbeats 8000000 in
private theorem seed7_8 : (fiber ![3,3,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_8) ?_ left7_8 right7_8 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_9 : Model 6 :=
  ⟨6,59,![63,95,13,23,30,46],![3,4,5,6,0,1,2]⟩

private def left7_9 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-10,-150,100,20,10,46,-15],
      ![7,105,-70,-13,-10,-28,9],
      ![-10,-150,100,19,15,38,-12],
      ![23,345,-230,-45,-35,-84,26],
      ![-74,-1110,740,149,113,261,-79],
      ![308,4622,-3081,-637,-470,-1053,311],
      ![-1579,-23726,15811,3347,2405,5253,-1511]]

private def right7_9 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-10,-840,520,80,100,226,-75],
      ![7,588,-364,-55,-73,-154,51],
      ![-10,-840,520,79,105,218,-72],
      ![23,1932,-1196,-183,-242,-498,164],
      ![-74,-6216,3848,593,779,1593,-523],
      ![308,25874,-16017,-2485,-3242,-6597,2159],
      ![-1579,-132677,82129,12821,16616,33675,-10985]]

set_option maxHeartbeats 8000000 in
private theorem seed7_9 : (fiber ![3,4,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_9) ?_ left7_9 right7_9 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model7_10 : Model 6 :=
  ⟨6,59,![63,95,15,30,45,54],![3,4,5,6,0,1,2]⟩

private def left7_10 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-45,-675,450,-75,561,-135,-80],
      ![22,330,-220,41,-281,68,40],
      ![-30,-450,300,-58,387,-94,-55],
      ![69,1035,-690,136,-895,218,127],
      ![-225,-3375,2250,-449,2929,-715,-415],
      ![953,14297,-9531,1919,-12440,3042,1760],
      ![-4974,-74651,49761,-10089,65085,-15937,-9195]]

private def right7_10 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of
    ![![-45,-3780,2340,-615,3396,-810,-485],
      ![22,1848,-1144,305,-1667,398,238],
      ![-30,-2520,1560,-418,2277,-544,-325],
      ![69,5796,-3588,964,-5242,1253,748],
      ![-225,-18900,11700,-3149,17104,-4090,-2440],
      ![953,80054,-49557,13355,-72479,17337,10337],
      ![-4974,-417857,258669,-69777,378447,-90547,-53961]]

set_option maxHeartbeats 8000000 in
private theorem seed7_10 : (fiber ![4,4,4,4,6,6,6]).Infinite := by
  refine certified (a := model7_10) ?_ left7_10 right7_10 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

def seeds7 : List (Fin 7 → ℕ) :=
  [ ![1,2,4,4,6,6,6],
    ![1,3,3,4,6,6,6],
    ![1,3,4,4,6,6,6],
    ![1,4,4,4,6,6,6],
    ![2,3,3,4,6,6,6],
    ![2,3,4,4,6,6,6],
    ![2,4,4,4,6,6,6],
    ![3,3,3,4,6,6,6],
    ![3,3,4,4,6,6,6],
    ![3,4,4,4,6,6,6],
    ![4,4,4,4,6,6,6] ]

theorem covers7 {b : Fin 7 → ℕ} (h : b ∈ seeds7) : (fiber b).Infinite := by
  simp only [seeds7,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed7_0
  · exact seed7_1
  · exact seed7_2
  · exact seed7_3
  · exact seed7_4
  · exact seed7_5
  · exact seed7_6
  · exact seed7_7
  · exact seed7_8
  · exact seed7_9
  · exact seed7_10

end Rays
end WordBases
