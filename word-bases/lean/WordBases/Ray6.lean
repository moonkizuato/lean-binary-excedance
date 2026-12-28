module
public import WordBases.Rays

/-! Explicit integer inverse certificates in arity 6.
Reproducible with checks/generate_rays.py. The kernel checks each matrix product. -/
@[expose] public section
namespace WordBases
namespace Rays
open Multiplicity

private def model6_0 : Model 5 :=
  ⟨5,23,![2,5,31,11,30],![1,2,4,5,0,3]⟩

private def left6_0 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-40,-25,70,120,-100,-24],
      ![20,13,-35,-60,50,12],
      ![-30,-20,53,90,-75,-18],
      ![75,51,-134,-225,188,45],
      ![-262,-181,473,786,-659,-157],
      ![1175,822,-2140,-3524,2965,702]]

private def right6_0 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-40,-145,430,480,-580,-144],
      ![20,73,-215,-240,290,72],
      ![-30,-110,323,360,-435,-108],
      ![75,276,-809,-900,1088,270],
      ![-262,-967,2831,3144,-3803,-943],
      ![1175,4347,-12715,-14099,17065,4227]]

set_option maxHeartbeats 8000000 in
private theorem seed6_0 : (fiber ![1,2,3,4,5,5]).Infinite := by
  refine certified (a := model6_0) ?_ left6_0 right6_0 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_1 : Model 5 :=
  ⟨5,30,![4,6,31,47,27],![1,2,5,0,3,4]⟩

private def left6_1 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![36,21,100,-576,180,240],
      ![-9,-5,-25,144,-45,-60],
      ![6,3,17,-96,30,40],
      ![-4,-1,-13,66,-21,-27],
      ![-11,-11,-20,158,-46,-70],
      ![128,94,290,-1907,570,825]]

private def right6_1 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![36,129,640,-3384,1260,1320],
      ![-9,-32,-160,846,-315,-330],
      ![6,21,107,-564,210,220],
      ![-4,-13,-73,378,-141,-147],
      ![-11,-44,-185,1016,-376,-400],
      ![128,478,2210,-11891,4410,4665]]

set_option maxHeartbeats 8000000 in
private theorem seed6_1 : (fiber ![1,2,4,5,5,5]).Infinite := by
  refine certified (a := model6_1) ?_ left6_1 right6_1 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_2 : Model 5 :=
  ⟨3,6,![1,31,59,23,30],![1,0,4,5,2,3]⟩

private def left6_2 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-5,0,40,-10,-20,-4],
      ![5,1,-40,10,20,4],
      ![-8,-1,52,-13,-24,-6],
      ![20,1,-104,26,43,14],
      ![-69,1,284,-71,-100,-45],
      ![305,-21,-979,245,265,185]]

private def right6_2 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-5,-45,700,-175,-440,-34],
      ![5,46,-700,175,440,34],
      ![-8,-73,1108,-277,-696,-54],
      ![20,181,-2744,686,1723,134],
      ![-69,-620,9392,-2348,-5896,-459],
      ![305,2724,-41239,10310,25885,2015]]

set_option maxHeartbeats 8000000 in
private theorem seed6_2 : (fiber ![1,3,4,4,5,5]).Infinite := by
  refine certified (a := model6_2) ?_ left6_2 right6_2 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_3 : Model 5 :=
  ⟨5,22,![2,31,47,30,45],![1,0,4,5,2,3]⟩

private def left6_3 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-80,45,-780,390,606,-180],
      ![40,-22,390,-195,-303,90],
      ![-55,30,-536,268,417,-124],
      ![127,-69,1238,-619,-964,287],
      ![-415,225,-4048,2024,3154,-940],
      ![1760,-953,17181,-8590,-13393,3995]]

private def right6_3 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-80,285,-4620,2310,3246,-1140],
      ![40,-142,2310,-1155,-1623,570],
      ![-55,195,-3176,1588,2232,-784],
      ![127,-450,7334,-3667,-5155,1811],
      ![-415,1470,-23968,11984,16849,-5920],
      ![1760,-6233,101661,-50830,-71473,25115]]

set_option maxHeartbeats 8000000 in
private theorem seed6_3 : (fiber ![1,4,4,4,5,5]).Infinite := by
  refine certified (a := model6_3) ?_ left6_3 right6_3 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_4 : Model 5 :=
  ⟨5,30,![3,6,31,13,29],![1,2,4,5,0,3]⟩

private def left6_4 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![36,-21,37,-216,30,135],
      ![-24,15,-25,144,-20,-90],
      ![36,-23,38,-216,30,135],
      ![-88,57,-94,528,-73,-330],
      ![301,-197,325,-1806,248,1129],
      ![-1327,876,-1447,7963,-1085,-4980]]

private def right6_4 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![36,-129,253,-864,30,675],
      ![-24,87,-169,576,-20,-450],
      ![36,-131,254,-864,30,675],
      ![-88,321,-622,2112,-73,-1650],
      ![301,-1100,2131,-7224,248,5644],
      ![-1327,4857,-9409,31849,-1085,-24885]]

set_option maxHeartbeats 8000000 in
private theorem seed6_4 : (fiber ![2,2,3,4,5,5]).Infinite := by
  refine certified (a := model6_4) ?_ left6_4 right6_4 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_5 : Model 5 :=
  ⟨5,30,![3,6,31,109,29],![1,2,5,0,3,4]⟩

private def left6_5 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-144,69,-143,414,30,-225],
      ![96,-45,95,-276,-20,150],
      ![-144,67,-142,414,30,-225],
      ![350,-162,344,-1005,-73,546],
      ![-1187,547,-1163,3402,248,-1847],
      ![5183,-2379,5063,-14822,-1085,8040]]

private def right6_5 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-144,501,-1007,3006,30,-2385],
      ![96,-333,671,-2004,-20,1590],
      ![-144,499,-1006,3006,30,-2385],
      ![350,-1212,2444,-7305,-73,5796],
      ![-1187,4108,-8285,24768,248,-19652],
      ![5183,-17928,36161,-108116,-1085,85785]]

set_option maxHeartbeats 8000000 in
private theorem seed6_5 : (fiber ![2,2,4,5,5,5]).Infinite := by
  refine certified (a := model6_5) ?_ left6_5 right6_5 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_6 : Model 5 :=
  ⟨5,30,![3,31,14,23,29],![1,3,4,5,0,2]⟩

private def left6_6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-24,-14,144,23,-76,-52],
      ![16,10,-96,-15,50,35],
      ![-24,-15,144,22,-74,-53],
      ![58,36,-348,-52,177,129],
      ![-195,-120,1170,171,-590,-436],
      ![843,514,-5057,-723,2531,1892]]

private def right6_6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-24,-86,576,167,-364,-268],
      ![16,58,-384,-111,242,179],
      ![-24,-87,576,166,-362,-269],
      ![58,210,-1392,-400,873,651],
      ![-195,-705,4680,1341,-2930,-2191],
      ![843,3043,-20231,-5781,12647,9479]]

set_option maxHeartbeats 8000000 in
private theorem seed6_6 : (fiber ![2,3,4,4,5,5]).Infinite := by
  refine certified (a := model6_6) ?_ left6_6 right6_6 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_7 : Model 5 :=
  ⟨5,23,![3,31,30,46,54],![1,3,4,5,0,2]⟩

private def left6_7 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![60,-30,-180,306,-195,40],
      ![-40,21,120,-205,131,-27],
      ![60,-32,-180,309,-198,41],
      ![-145,78,435,-749,481,-100],
      ![488,-264,-1464,2526,-1625,339],
      ![-2115,1149,6346,-10966,7064,-1478]]

private def right6_7 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![60,-210,-720,1746,-1095,220],
      ![-40,141,480,-1165,731,-147],
      ![60,-212,-720,1749,-1098,221],
      ![-145,513,1740,-4229,2656,-535],
      ![488,-1728,-5856,14238,-8945,1803],
      ![-2115,7494,25381,-61726,38789,-7823]]

set_option maxHeartbeats 8000000 in
private theorem seed6_7 : (fiber ![2,4,4,4,5,5]).Infinite := by
  refine certified (a := model6_7) ?_ left6_7 right6_7 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_8 : Model 5 :=
  ⟨5,29,![31,7,14,15,54],![2,3,4,5,0,1]⟩

private def left6_8 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-24,120,48,-99,-30,-14],
      ![15,-75,-28,64,15,9],
      ![-23,115,42,-100,-20,-14],
      ![57,-285,-103,251,45,35],
      ![-196,980,352,-871,-144,-121],
      ![864,-4319,-1545,3865,600,535]]

private def right6_8 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-24,480,192,-603,42,-86],
      ![15,-300,-118,379,-30,54],
      ![-23,460,180,-583,49,-83],
      ![57,-1140,-445,1448,-126,206],
      ![-196,3920,1528,-4987,444,-709],
      ![864,-17279,-6729,22009,-1992,3127]]

set_option maxHeartbeats 8000000 in
private theorem seed6_8 : (fiber ![3,3,4,4,5,5]).Infinite := by
  refine certified (a := model6_8) ?_ left6_8 right6_8 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_9 : Model 5 :=
  ⟨5,29,![31,11,23,30,46],![2,3,4,5,0,1]⟩

private def left6_9 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-20,100,10,-40,-74,25],
      ![11,-55,-5,20,44,-15],
      ![-17,85,8,-30,-70,24],
      ![43,-215,-21,75,180,-62],
      ![-151,755,76,-262,-639,221],
      ![679,-3394,-350,1175,2895,-1005]]

private def right6_9 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-20,400,70,-160,-434,145],
      ![11,-220,-38,86,242,-81],
      ![-17,340,59,-132,-376,126],
      ![43,-860,-150,333,954,-320],
      ![-151,3020,529,-1168,-3357,1127],
      ![679,-13579,-2387,5249,15117,-5079]]

set_option maxHeartbeats 8000000 in
private theorem seed6_9 : (fiber ![3,4,4,4,5,5]).Infinite := by
  refine certified (a := model6_9) ?_ left6_9 right6_9 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model6_10 : Model 5 :=
  ⟨5,23,![31,27,29,30,58],![2,3,4,5,0,1]⟩

private def left6_10 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-20,60,-80,250,-224,15],
      ![6,-18,24,-81,74,-5],
      ![-7,21,-27,95,-88,6],
      ![15,-45,56,-202,189,-13],
      ![-47,141,-171,627,-591,41],
      ![194,-581,691,-2564,2430,-170]]

private def right6_10 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
    ![![-20,240,-440,1270,-1124,75],
      ![6,-72,132,-387,344,-23],
      ![-7,84,-153,452,-403,27],
      ![15,-180,326,-967,864,-58],
      ![-47,564,-1017,3024,-2706,182],
      ![194,-2327,4183,-12458,11160,-752]]

set_option maxHeartbeats 8000000 in
private theorem seed6_10 : (fiber ![4,4,4,4,5,5]).Infinite := by
  refine certified (a := model6_10) ?_ left6_10 right6_10 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

def seeds6 : List (Fin 6 → ℕ) :=
  [ ![1,2,3,4,5,5],
    ![1,2,4,5,5,5],
    ![1,3,4,4,5,5],
    ![1,4,4,4,5,5],
    ![2,2,3,4,5,5],
    ![2,2,4,5,5,5],
    ![2,3,4,4,5,5],
    ![2,4,4,4,5,5],
    ![3,3,4,4,5,5],
    ![3,4,4,4,5,5],
    ![4,4,4,4,5,5] ]

theorem covers6 {b : Fin 6 → ℕ} (h : b ∈ seeds6) : (fiber b).Infinite := by
  simp only [seeds6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed6_0
  · exact seed6_1
  · exact seed6_2
  · exact seed6_3
  · exact seed6_4
  · exact seed6_5
  · exact seed6_6
  · exact seed6_7
  · exact seed6_8
  · exact seed6_9
  · exact seed6_10

end Rays
end WordBases
