module
public import WordBases.Rays

/-! Explicit integer inverse certificates in arity 5.
Reproducible with checks/generate_rays.py. The kernel checks each matrix product. -/
@[expose] public section
namespace WordBases
namespace Rays
open Multiplicity

private def model5_0 : Model 4 :=
  ⟨2,3,![2,13,15,30],![1,0,2,3,4]⟩

private def left5_0 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![0,5,20,-30,6],
      ![0,-2,-10,15,-3],
      ![1,2,13,-20,4],
      ![-5,-3,-28,45,-9],
      ![25,5,85,-144,29]]

private def right5_0 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![0,5,20,-30,6],
      ![0,-2,-10,15,-3],
      ![1,5,22,-35,7],
      ![-5,-18,-73,120,-24],
      ![25,80,310,-519,104]]

set_option maxHeartbeats 8000000 in
private theorem seed5_0 : (fiber ![1,3,3,4,4]).Infinite := by
  refine certified (a := model5_0) ?_ left5_0 right5_0 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_1 : Model 4 :=
  ⟨5,22,![2,15,30,45],![1,0,2,3,4]⟩

private def left5_1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![-80,45,-390,606,-180],
      ![40,-22,195,-303,90],
      ![-55,30,-268,417,-124],
      ![127,-69,619,-964,287],
      ![-415,225,-2024,3154,-940]]

private def right5_1 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![-80,285,-2310,3246,-1140],
      ![40,-142,1155,-1623,570],
      ![-55,195,-1588,2232,-784],
      ![127,-450,3667,-5155,1811],
      ![-415,1470,-11984,16849,-5920]]

set_option maxHeartbeats 8000000 in
private theorem seed5_1 : (fiber ![1,4,4,4,4]).Infinite := by
  refine certified (a := model5_1) ?_ left5_1 right5_1 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_2 : Model 4 :=
  ⟨1,1,![6,7,30,45],![0,1,2,3,4]⟩

private def left5_2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![0,25,-15,-24,15],
      ![1,-17,10,16,-10],
      ![-2,26,-15,-24,15],
      ![5,-62,36,56,-35],
      ![-16,203,-120,-179,112]]

private def right5_2 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![0,25,-15,-24,15],
      ![1,7,-5,-8,5],
      ![-2,-22,15,24,-15],
      ![5,58,-39,-64,40],
      ![-16,-181,120,205,-128]]

set_option maxHeartbeats 8000000 in
private theorem seed5_2 : (fiber ![2,2,3,4,4]).Infinite := by
  refine certified (a := model5_2) ?_ left5_2 right5_2 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_3 : Model 4 :=
  ⟨4,13,![3,14,23,30],![1,2,0,3,4]⟩

private def left5_3 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![20,10,-25,20,-24],
      ![-13,-6,17,-14,16],
      ![19,9,-26,22,-24],
      ![-45,-22,64,-55,58],
      ![149,75,-219,190,-195]]

private def right5_3 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![20,70,-145,200,-144],
      ![-13,-45,95,-131,94],
      ![19,66,-140,193,-138],
      ![-45,-157,334,-460,328],
      ![149,522,-1113,1531,-1089]]

set_option maxHeartbeats 8000000 in
private theorem seed5_3 : (fiber ![2,3,4,4,4]).Infinite := by
  refine certified (a := model5_3) ?_ left5_3 right5_3 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_4 : Model 4 :=
  ⟨4,13,![3,23,30,46],![1,0,2,3,4]⟩

private def left5_4 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![20,10,20,-74,25],
      ![-13,-6,-14,50,-17],
      ![19,9,22,-76,26],
      ![-45,-22,-55,186,-64],
      ![149,75,190,-633,219]]

private def right5_4 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![20,70,200,-434,145],
      ![-13,-45,-131,284,-95],
      ![19,66,193,-418,140],
      ![-45,-157,-460,996,-334],
      ![149,522,1531,-3315,1113]]

set_option maxHeartbeats 8000000 in
private theorem seed5_4 : (fiber ![2,4,4,4,4]).Infinite := by
  refine certified (a := model5_4) ?_ left5_4 right5_4 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_5 : Model 4 :=
  ⟨3,6,![7,15,30,45],![0,1,2,3,4]⟩

private def left5_5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![25,10,-50,26,-10],
      ![-14,-4,27,-15,6],
      ![20,5,-38,22,-9],
      ![-47,-11,89,-53,22],
      ![155,35,-294,179,-75]]

private def right5_5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![25,85,-200,176,-85],
      ![-14,-46,111,-99,48],
      ![20,65,-158,142,-69],
      ![-47,-152,371,-335,163],
      ![155,500,-1224,1109,-540]]

set_option maxHeartbeats 8000000 in
private theorem seed5_5 : (fiber ![3,3,4,4,4]).Infinite := by
  refine certified (a := model5_5) ?_ left5_5 right5_5 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_6 : Model 4 :=
  ⟨5,26,![13,29,30,43],![1,0,2,3,4]⟩

private def left5_6 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![35,-20,570,-524,-60],
      ![-11,6,-177,164,18],
      ![12,-6,191,-178,-19],
      ![-24,11,-378,354,37],
      ![71,-30,1107,-1041,-107]]

private def right5_6 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![35,-230,3405,-2834,-375],
      ![-11,72,-1068,890,117],
      ![12,-78,1163,-970,-127],
      ![-24,155,-2322,1938,253],
      ![71,-456,6858,-5727,-746]]

set_option maxHeartbeats 8000000 in
private theorem seed5_6 : (fiber ![3,4,4,4,4]).Infinite := by
  refine certified (a := model5_6) ?_ left5_6 right5_6 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

private def model5_7 : Model 4 :=
  ⟨5,22,![27,29,30,58],![0,1,2,3,4]⟩

private def left5_7 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![-20,-60,150,-84,15],
      ![6,18,-51,32,-5],
      ![-7,-20,60,-39,6],
      ![15,41,-127,84,-13],
      ![-47,-124,392,-262,41]]

private def right5_7 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    ![![-20,-300,630,-384,75],
      ![6,90,-195,122,-23],
      ![-7,-104,228,-144,27],
      ![15,221,-487,309,-58],
      ![-47,-688,1520,-967,182]]

set_option maxHeartbeats 8000000 in
private theorem seed5_7 : (fiber ![4,4,4,4,4]).Infinite := by
  refine certified (a := model5_7) ?_ left5_7 right5_7 ?_ ?_
  · unfold formatOK; decide +kernel
  · unfold rightInverse; decide +kernel
  · unfold rightInverse; decide +kernel

def seeds5 : List (Fin 5 → ℕ) :=
  [ ![1,3,3,4,4],
    ![1,4,4,4,4],
    ![2,2,3,4,4],
    ![2,3,4,4,4],
    ![2,4,4,4,4],
    ![3,3,4,4,4],
    ![3,4,4,4,4],
    ![4,4,4,4,4] ]

theorem covers5 {b : Fin 5 → ℕ} (h : b ∈ seeds5) : (fiber b).Infinite := by
  simp only [seeds5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed5_0
  · exact seed5_1
  · exact seed5_2
  · exact seed5_3
  · exact seed5_4
  · exact seed5_5
  · exact seed5_6
  · exact seed5_7

end Rays
end WordBases
