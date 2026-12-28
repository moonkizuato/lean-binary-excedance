module
public import WordBases.EightMarks

/-! The eight initial bases and a ninth basis at offset one.
Each matrix has a supplied integer right inverse, checked entry by entry. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Eight
open SequenceProofs RisingRows Matrix Finset

def starts : Fin 8 → Fin 8 → ℕ :=
  ![![1,15,23,27,127,191,223,254],
    ![1,15,23,30,127,191,223,251],
    ![1,15,27,30,127,191,223,247],
    ![1,23,27,30,127,191,223,239],
    ![2,15,23,27,127,191,223,253],
    ![2,15,23,29,127,191,223,251],
    ![2,15,27,29,127,191,223,247],
    ![2,23,27,29,127,191,223,239]]

def ninth : Fin 8 → ℕ := ![5,31,47,62,255,383,447,507]

private def inverses : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![8,-7,13,-37,142,-686,3996,-27252],
      ![-42,42,-81,236,-922,4520,-26663,183862],
      ![28,-28,53,-151,577,-2770,16023,-108493],
      ![-28,28,-55,162,-637,3135,-18536,127988],
      ![120,-120,240,-720,2880,-14397,86339,-603889],
      ![-140,140,-280,840,-3360,16797,-100738,704662],
      ![56,-56,112,-336,1344,-6719,40299,-281918],
      ![-1,1,-2,6,-24,120,-720,5040]],
    ![![5,-4,7,-19,70,-326,1836,-12132],
      ![45,-45,87,-250,956,-4570,26233,-175826],
      ![50,-50,94,-265,1000,-4735,26991,-179977],
      ![1,-1,2,-6,24,-120,720,-5040],
      ![-360,360,-684,1944,-7380,35103,-200797,1342559],
      ![450,-450,855,-2430,9225,-43878,250982,-1677998],
      ![-200,200,-380,1080,-4100,19501,-111541,745682],
      ![10,-10,19,-54,205,-975,5576,-37268]],
    ![![5,-4,7,-19,70,-326,1836,-12132],
      ![-75,75,-138,383,-1429,6710,-38012,252301],
      ![-10,10,-19,54,-205,975,-5576,37268],
      ![1,-1,2,-6,24,-120,720,-5040],
      ![300,-300,555,-1545,5775,-27147,153884,-1021684],
      ![-400,400,-740,2060,-7700,36197,-205198,1362522],
      ![200,-200,370,-1030,3850,-18099,102609,-681408],
      ![-20,20,-37,103,-385,1810,-10263,68173]],
    ![![5,-4,7,-19,70,-326,1836,-12132],
      ![20,-20,37,-103,385,-1810,10263,-68173],
      ![-10,10,-19,54,-205,975,-5576,37268],
      ![1,-1,2,-6,24,-120,720,-5040],
      ![-60,60,-108,296,-1096,5123,-28953,192039],
      ![90,-90,162,-444,1644,-7683,43400,-287630],
      ![-60,60,-108,296,-1096,5121,-28913,191450],
      ![15,-15,27,-74,274,-1280,7223,-47782]],
    ![![-1,1,-2,6,-24,120,-720,5040],
      ![28,-14,17,-30,58,-44,-959,14014],
      ![0,0,-3,17,-95,590,-4137,32627],
      ![14,-7,8,-13,21,13,-644,7784],
      ![-140,70,-70,70,140,-2377,22619,-208249],
      ![168,-84,84,-84,-168,2853,-27154,250054],
      ![-70,35,-35,35,70,-1189,11319,-104258],
      ![2,-1,1,-1,-2,34,-324,2988]],
    ![![-1,1,-2,6,-24,120,-720,5040],
      ![-40,20,-23,40,-84,150,313,-8786],
      ![-36,18,-24,53,-164,653,-3177,18239],
      ![-2,1,-1,1,2,-34,324,-2988],
      ![288,-144,180,-360,972,-3201,11747,-41569],
      ![-360,180,-225,450,-1215,4002,-14698,52162],
      ![160,-80,100,-200,540,-1779,6539,-23278],
      ![-8,4,-5,10,-27,89,-328,1180]],
    ![![-1,1,-2,6,-24,120,-720,5040],
      ![44,-22,34,-89,327,-1542,8860,-59963],
      ![8,-4,5,-10,27,-89,328,-1180],
      ![-2,1,-1,1,2,-34,324,-2988],
      ![-180,90,-135,345,-1245,5793,-32956,221396],
      ![240,-120,180,-460,1660,-7723,43922,-294918],
      ![-120,60,-90,230,-830,3861,-21951,147312],
      ![12,-6,9,-23,83,-386,2193,-14699]],
    ![![-1,1,-2,6,-24,120,-720,5040],
      ![-12,6,-9,23,-83,386,-2193,14699],
      ![8,-4,5,-10,27,-89,328,-1180],
      ![-2,1,-1,1,2,-34,324,-2988],
      ![32,-16,28,-80,312,-1533,9063,-62553],
      ![-48,24,-42,120,-468,2301,-13624,94258],
      ![32,-16,28,-80,312,-1535,9103,-63142],
      ![-8,4,-7,20,-78,384,-2281,15866]]]

private def inverse9 : Fin 8 → Fin 8 → ℤ :=
  ![![-85,213,-689,2840,-14350,86142,-599850,4757136],
    ![-56,140,-451,1852,-9328,55846,-388017,3071446],
    ![-630,1575,-5088,20954,-105810,634865,-4419212,35036043],
    ![-14,35,-113,465,-2346,14063,-97797,774592],
    ![2800,-7000,22610,-93100,470050,-2819947,19627008,-155589673],
    ![-3360,8400,-27132,111720,-564060,3383937,-23552425,186707886],
    ![1400,-3500,11305,-46550,235025,-1409974,9813517,-77795074],
    ![-40,100,-323,1330,-6715,40285,-280387,2222732]]

private theorem certified (M : Matrix (Fin 8) (Fin 8) ℤ) (cols : Fin 8 → Fin 8 → ℤ)
    (inv : ∀ i j, dot (M i) (cols j) = if i=j then 1 else 0) : M.det^2=1 := by
  apply unit_from_right (Matrix.of fun i j => cols j i)
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply,← inv,← dot_sum]
  rfl

set_option maxRecDepth 7000 in
set_option maxHeartbeats 15000000 in
private theorem initial_inverses : ∀ t i j, dot (rawRow (starts t i)) (inverses t j) =
    if i=j then 1 else 0 := by
  decide +kernel

theorem starts_unit (t : Fin 8) : (Tiles.diagonal 0 (starts t)).det^2=1 := by
  apply certified _ (inverses t)
  intro i j
  have a : ∀ t i, starts t i ∈ pool := by decide +kernel
  have e : Tiles.diagonal 0 (starts t) i = rawRow (starts t i) := by
    funext k
    simpa only [Tiles.diagonal,Matrix.of_apply,Nat.zero_add] using (raw_valid _ (a t i) k).symm
  rw [e]
  exact initial_inverses t i j

set_option maxRecDepth 7000 in
set_option maxHeartbeats 15000000 in
theorem ninth_unit : (Tiles.diagonal 1 ninth).det^2=1 := by
  apply certified _ inverse9
  decide +kernel

theorem starts_mem (t : Fin 8) : codes (starts t) ∈ single 0 profile := by
  have w : ∀ u i, wt (starts u i) = raised 0 profile i := by decide +kernel
  have g : ∀ u i, starts u i < 2^(wt (starts u i)+1) := by decide +kernel
  refine ⟨⟨starts t,starts_unit t,w t,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact g t i

theorem ninth_mem : codes ninth ∈ single 1 profile := by
  have g : ∀ i, ninth i < 2^(wt (ninth i)+1) := by decide +kernel
  refine ⟨⟨ninth,ninth_unit,by decide +kernel,rfl⟩,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact g i

theorem ninth_late : codes ninth ∉ up '' single 0 profile := by
  rintro ⟨S,_,e⟩
  have t : 62 ∈ up S := by
    rw [e]
    exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
  obtain ⟨i,_,h⟩ := mem_image.mp t
  change 2*i+1=62 at h
  omega

def initial := univ.image (fun t => codes (starts t))

theorem initial_card : initial.card=8 := by decide +kernel

end WordBases.Pieces.WindowPoly.Eight
