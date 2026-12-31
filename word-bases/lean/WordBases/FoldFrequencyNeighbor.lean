module
public import WordBases.FoldFrequencyExamples

/-! Every marked length is preceded by an unmarked neighbor, with a jump of exactly 65. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem hits_in_cell (h : startN ≤ n) (e : nominalWidth n=k) :
    (early n).ncard=1 ↔ Block (k+1) n := by
  rw [block_rule h]
  constructor
  · rintro ⟨d,q⟩
    have a := below_next h q le_rfl (min_label h q)
    have b := ((block_iff h d).mp q).2.1
    rwa [show k+1=d by omega]
  exact fun q => ⟨_,q⟩

theorem before_point (p : 20001 ≤ k) (a : 1 ≤ j) (b : j ≤ size (k+1)) :
    let m := point (k+1) j-1
    startN ≤ m ∧ nominalWidth m=k ∧ (early m).ncard=0 ∧
    delta m+65=delta (point (k+1) j) := by
  let m := point (k+1) j-1
  have g : 20002 ≤ k+1 := by omega
  have r : turn (k+1) ≤ m := by unfold m;have := point_eq (k+1) j;omega
  obtain ⟨h,e,w,f⟩ := point_spec p a b
  obtain ⟨u,t,_,_⟩ := extremal_points p
  have l := u.trans r
  have z := cell_points p
  have y : m ≤ last (k+1) := by unfold m;have := (full_bounds g).2.2 w;omega
  have q := (cell_iff l p).mpr ⟨by omega,by omega⟩
  have s : (early m).ncard=0 := by
    by_contra! d
    have o := at_most_one l
    have c := ((hits_in_cell l q).mp (by omega)).1
    unfold m point at c
    omega
  refine ⟨l,q,s,?_⟩
  have x : extra m (k+1)+1=j := by unfold m point extra;omega
  have := at_base l q
  have := delta_add l
  have := at_base h e
  have := delta_add h
  have := large h
  change delta m+65=_
  unfold m at *
  omega

def choose (x : ℝ) (d : ℕ) := max 1 ⌊x*size d⌋₊

theorem choose_bounds (p : 20002 ≤ d) (l : 0 ≤ x) (r : x ≤ 1) :
    1 ≤ choose x d ∧ choose x d ≤ size d ∧
    (choose x d:ℝ) ≤ x*size d+1 ∧ x*size d ≤ (choose x d:ℝ)+1 := by
  have t : 0 ≤ x*(size d:ℝ) := mul_nonneg l (Nat.cast_nonneg _)
  have a := Nat.floor_le t
  have b := Nat.lt_floor_add_one (x*(size d:ℝ))
  have c : x*(size d:ℝ) ≤ size d := mul_le_of_le_one_left (Nat.cast_nonneg _) r
  have f : ⌊x*size d⌋₊ ≤ size d := by exact_mod_cast a.trans c
  unfold choose
  refine ⟨le_max_left ..,max_le (size_bounds p).2.2.1 f,?_⟩
  by_cases q : 1 ≤ ⌊x*size d⌋₊
  · rw [max_eq_right q]
    constructor <;> linarith only [a,b]
  rw [max_eq_left (by omega : ⌊x*size d⌋₊ ≤ 1),Nat.cast_one]
  have g : (⌊x*size d⌋₊:ℝ) ≤ 1 := by exact_mod_cast (show ⌊x*size d⌋₊ ≤ 1 by omega)
  constructor <;> linarith only [t,b,g]

theorem choose_approx (p : 20002 ≤ d) (l : 0 ≤ x) (r : x ≤ 1) :
    22*x*d ≤ 33*(choose x d:ℝ)+66 ∧ 33*(choose x d:ℝ) ≤ 22*x*d+44 := by
  obtain ⟨_,_,a,b⟩ := choose_bounds p l r
  obtain ⟨c,f,_⟩ := size_bounds p
  have u : 2*(d:ℝ) ≤ 3*(size d:ℝ)+3 := by exact_mod_cast c
  have v : 3*(size d:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast f
  have s := mul_le_mul_of_nonneg_left u l
  have t := mul_le_mul_of_nonneg_left v l
  constructor <;> linarith only [a,b,s,t,r]

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite.Movement.Frequency
