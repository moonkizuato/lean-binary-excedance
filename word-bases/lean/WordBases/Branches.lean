module
public import WordBases.GapVolume

/-! Integer certificates for the large representatives at weight three. -/
@[expose] public section
namespace WordBases
namespace Large

theorem branch13 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (0,1,0) (a,1,0) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-2,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (0,1,0) (a,1,0) (b,0,1) - 1 = value xs ((2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch14 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (1,0,0) (a,0,1) (b,1,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(1,[1,2]), (-5,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (8) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (1,0,0) (a,0,1) (b,1,1) - 1 = value xs ((8,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch16 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (1,0,0) (a,1,0) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-2,[1,2]), (-2,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (4) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (1,0,0) (a,1,0) (b,0,1) - 1 = value xs ((4,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch17 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (1,1,0) (a,0,1) (b,1,1) ≠ (-1) := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-1,[1,2]), (5,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (-8) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (1,1,0) (a,0,1) (b,1,1) - (-1) = value xs ((-8,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch19 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (a,0,0) (0,0,1) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-1,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (1) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (a,0,0) (0,0,1) (b,0,1) - 1 = value xs ((1,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch20 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (a,0,0) (0,1,0) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-2,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (a,0,0) (0,1,0) (b,0,1) - 1 = value xs ((2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch21 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (a,0,0) (b,1,0) (0,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-2,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (a,0,0) (b,1,0) (0,0,1) - 1 = value xs ((2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch22 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,0,0) (a,1,0) (0,0,1) (b,0,1) ≠ (-1) := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(1,[1,2]), (1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (-1) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (a,1,0) (0,0,1) (b,0,1) - (-1) = value xs ((-1,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch28 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (0,1,0) (a,1,0) (0,0,1) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-1,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (1) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,1,0) (a,1,0) (0,0,1) (b,0,1) - 1 = value xs ((1,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch38 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (1,0,0) (0,1,0) (a,1,0) (b,0,1) ≠ (-1) := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(2,[1,2]), (1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (-2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (1,0,0) (0,1,0) (a,1,0) (b,0,1) - (-1) = value xs ((-2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch39 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (1,0,0) (0,1,0) (a,2,0) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-2,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (1,0,0) (0,1,0) (a,2,0) (b,0,1) - 1 = value xs ((2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch60 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (a,0,0) (0,1,0) (0,0,1) (b,0,1) ≠ 1 := by
  let xs := [a,b]
  let leading : List ℕ := [2,2]
  let tail : List Term :=
    [(-1,[1,2]), (-1,[2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (1) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,1,0) (0,0,1) (b,0,1) - 1 = value xs ((1,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem branch72 (a b c d e : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) (he : 32 ≤ e) :
    det4 (0,0,0) (1,0,0) (a,b,0) (c,d,e) ≠ (-1) := by
  let xs := [a,b,c,d,e]
  let leading : List ℕ := [2,3,2,3,4]
  let tail : List Term :=
    [(1,[1,1,1,1,2]), (2,[1,1,1,2,2]), (-2,[1,1,1,2,3]), (4,[1,1,2,2,2]),
     (-4,[1,1,2,2,3]), (-6,[1,1,2,3,3]), (6,[1,1,2,3,4]), (1,[1,2,1,1,1]),
     (-1,[1,2,1,1,2]), (-2,[1,2,1,2,2]), (2,[1,2,1,2,3]), (-4,[1,2,2,2,2]),
     (4,[1,2,2,2,3]), (6,[1,2,2,3,3]), (-6,[1,2,2,3,4]), (2,[2,2,1,1,1]),
     (-2,[2,2,1,1,2]), (-4,[2,2,1,2,2]), (4,[2,2,1,2,3]), (-8,[2,2,2,2,2]),
     (8,[2,2,2,2,3]), (12,[2,2,2,3,3]), (-12,[2,2,2,3,4]), (-2,[2,3,1,1,1]),
     (2,[2,3,1,1,2]), (4,[2,3,1,2,2]), (-4,[2,3,1,2,3]), (8,[2,3,2,2,2]),
     (-8,[2,3,2,2,3]), (-12,[2,3,2,3,3])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd,he]
  have good := nonzero xs leading (12) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (0,0,0) (1,0,0) (a,b,0) (c,d,e) - (-1) = value xs ((12,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone000 (a b : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) :
    det4 (a,0,0) (0,a+1,0) (1,a,0) (b,0,1) ≠ (-1) := by
  let xs := [a,b]
  let leading : List ℕ := [6,2]
  let tail : List Term :=
    [(1,[1,1]), (-1,[3,1]), (2,[3,2]), (1,[6,1]),
     (1,[4,1]), (-2,[4,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb]
  have good := nonzero xs leading (-2) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+1,0) (1,a,0) (b,0,1) - (-1) = value xs ((-2,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone001 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a,0,0) (0,a+1,0) (1,a+b,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,3,2]
  let tail : List Term :=
    [(1,[1,1,1]), (2,[3,3,1]), (-4,[3,3,2]), (-8,[6,3,1]),
     (-3,[3,1,1]), (6,[3,1,2]), (15,[6,2,1]), (-30,[6,2,2]),
     (-5,[4,2,1]), (10,[4,2,2]), (6,[4,1,1]), (-12,[4,1,2]),
     (-6,[6,1,1]), (12,[6,1,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (16) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+1,0) (1,a+b,0) (c,0,1) - (-1) = value xs ((16,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone010 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a,0,0) (0,a+b+1,0) (1,a,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,3,2]
  let tail : List Term :=
    [(1,[1,1,1]), (2,[3,1,1]), (-4,[3,1,2]), (-12,[6,2,1]),
     (24,[6,2,2]), (-3,[3,3,1]), (6,[3,3,2]), (9,[6,3,1]),
     (-5,[4,1,1]), (10,[4,1,2]), (4,[6,1,1]), (-8,[6,1,2]),
     (6,[4,2,1]), (-12,[4,2,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (-18) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+b+1,0) (1,a,0) (c,0,1) - (-1) = value xs ((-18,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone011 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a,0,0) (0,a+b+1,0) (1,a+b,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,6,2]
  let tail : List Term :=
    [(1,[1,1,1]), (-1,[3,3,1]), (2,[3,3,2]), (3,[6,6,1]),
     (1,[4,2,1]), (-2,[4,2,2]), (-2,[6,3,1]), (4,[6,3,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (-6) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+b+1,0) (1,a+b,0) (c,0,1) - (-1) = value xs ((-6,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone012 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a,0,0) (0,a+b+1,0) (1,a+b+c,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,3,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,3,3,1]), (-4,[3,3,3,2]), (-12,[6,6,3,1]),
     (-3,[3,3,1,1]), (6,[3,3,1,2]), (15,[6,6,2,1]), (-30,[6,6,2,2]),
     (-5,[4,2,2,1]), (10,[4,2,2,2]), (4,[6,3,3,1]), (-8,[6,3,3,2]),
     (6,[4,2,1,1]), (-12,[4,2,1,2]), (-6,[6,3,1,1]), (12,[6,3,1,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (24) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+b+1,0) (1,a+b+c,0) (d,0,1) - (-1) = value xs ((24,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone021 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a,0,0) (0,a+b+c+1,0) (1,a+b,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,3,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,3,1,1]), (-4,[3,3,1,2]), (-12,[6,6,2,1]),
     (24,[6,6,2,2]), (-3,[3,3,3,1]), (6,[3,3,3,2]), (15,[6,6,3,1]),
     (-5,[4,2,1,1]), (10,[4,2,1,2]), (4,[6,3,1,1]), (-8,[6,3,1,2]),
     (6,[4,2,2,1]), (-12,[4,2,2,2]), (-6,[6,3,3,1]), (12,[6,3,3,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (-30) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a,0,0) (0,a+b+c+1,0) (1,a+b,0) (d,0,1) - (-1) = value xs ((-30,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone100 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a+b,0,0) (0,a+1,0) (1,a,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,2,2]
  let tail : List Term :=
    [(1,[1,1,1]), (-1,[3,1,1]), (2,[3,1,2]), (3,[6,1,1]),
     (-6,[6,1,2]), (1,[4,2,1]), (-2,[4,2,2]), (-2,[6,2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (4) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b,0,0) (0,a+1,0) (1,a,0) (c,0,1) - (-1) = value xs ((4,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone101 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a+b,0,0) (0,a+1,0) (1,a+b,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,6,2]
  let tail : List Term :=
    [(1,[1,1,1]), (2,[3,3,1]), (-4,[3,3,2]), (-12,[6,3,1]),
     (24,[6,3,2]), (-3,[3,1,1]), (6,[3,1,2]), (9,[6,2,1]),
     (-18,[6,2,2]), (-5,[4,4,1]), (10,[4,4,2]), (4,[6,6,1]),
     (6,[4,2,1]), (-12,[4,2,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (-8) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b,0,0) (0,a+1,0) (1,a+b,0) (c,0,1) - (-1) = value xs ((-8,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone102 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a+b,0,0) (0,a+1,0) (1,a+b+c,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,3,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,3,3,1]), (-4,[3,3,3,2]), (-12,[6,3,3,1]),
     (24,[6,3,3,2]), (-3,[3,1,1,1]), (6,[3,1,1,2]), (15,[6,2,2,1]),
     (-30,[6,2,2,2]), (-5,[4,4,2,1]), (10,[4,4,2,2]), (4,[6,6,3,1]),
     (6,[4,2,1,1]), (-12,[4,2,1,2]), (-6,[6,2,1,1]), (12,[6,2,1,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (-8) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b,0,0) (0,a+1,0) (1,a+b+c,0) (d,0,1) - (-1) = value xs ((-8,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone110 (a b c : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) :
    det4 (a+b,0,0) (0,a+b+1,0) (1,a,0) (c,0,1) ≠ (-1) := by
  let xs := [a,b,c]
  let leading : List ℕ := [6,6,2]
  let tail : List Term :=
    [(1,[1,1,1]), (2,[3,1,1]), (-4,[3,1,2]), (-8,[6,2,1]),
     (16,[6,2,2]), (-3,[3,3,1]), (6,[3,3,2]), (15,[6,3,1]),
     (-30,[6,3,2]), (-5,[4,2,1]), (10,[4,2,2]), (6,[4,4,1]),
     (-12,[4,4,2]), (-6,[6,6,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc]
  have good := nonzero xs leading (12) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b,0,0) (0,a+b+1,0) (1,a,0) (c,0,1) - (-1) = value xs ((12,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone120 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a+b,0,0) (0,a+b+c+1,0) (1,a,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,3,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,1,1,1]), (-4,[3,1,1,2]), (-12,[6,2,2,1]),
     (24,[6,2,2,2]), (-3,[3,3,3,1]), (6,[3,3,3,2]), (15,[6,3,3,1]),
     (-30,[6,3,3,2]), (-5,[4,2,1,1]), (10,[4,2,1,2]), (4,[6,2,1,1]),
     (-8,[6,2,1,2]), (6,[4,4,2,1]), (-12,[4,4,2,2]), (-6,[6,6,3,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (12) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b,0,0) (0,a+b+c+1,0) (1,a,0) (d,0,1) - (-1) = value xs ((12,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone201 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a+b+c,0,0) (0,a+1,0) (1,a+b,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,2,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,3,1,1]), (-4,[3,3,1,2]), (-12,[6,3,1,1]),
     (24,[6,3,1,2]), (-3,[3,1,1,1]), (6,[3,1,1,2]), (15,[6,2,1,1]),
     (-30,[6,2,1,2]), (-5,[4,4,2,1]), (10,[4,4,2,2]), (4,[6,6,2,1]),
     (6,[4,2,2,1]), (-12,[4,2,2,2]), (-6,[6,2,2,1]), (12,[6,2,2,2])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (-8) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b+c,0,0) (0,a+1,0) (1,a+b,0) (d,0,1) - (-1) = value xs ((-8,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

theorem cone210 (a b c d : ℕ)
    (ha : 32 ≤ a) (hb : 32 ≤ b) (hc : 32 ≤ c) (hd : 32 ≤ d) :
    det4 (a+b+c,0,0) (0,a+b+1,0) (1,a,0) (d,0,1) ≠ (-1) := by
  let xs := [a,b,c,d]
  let leading : List ℕ := [6,6,2,2]
  let tail : List Term :=
    [(1,[1,1,1,1]), (2,[3,1,1,1]), (-4,[3,1,1,2]), (-12,[6,2,1,1]),
     (24,[6,2,1,2]), (-3,[3,3,1,1]), (6,[3,3,1,2]), (15,[6,3,1,1]),
     (-30,[6,3,1,2]), (-5,[4,2,2,1]), (10,[4,2,2,2]), (4,[6,2,2,1]),
     (-8,[6,2,2,2]), (6,[4,4,2,1]), (-12,[4,4,2,2]), (-6,[6,6,2,1])]
  have ht : tall xs := by simp [xs,tall,ha,hb,hc,hd]
  have good := nonzero xs leading (12) tail ht rfl (by unfold leading tail; decide +kernel)
  have eq : det4 (a+b+c,0,0) (0,a+b+1,0) (1,a,0) (d,0,1) - (-1) = value xs ((12,leading)::tail) := by
    simp only [xs,leading,tail,det4,px,py,pz,value,score]
    push_cast
    simp only [pow_add,six_pow,four_pow]
    ring
  exact sub_ne_zero.mp (by rw [eq]; exact good)

end Large
end WordBases
