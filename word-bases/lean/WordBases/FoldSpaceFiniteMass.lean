module
public import WordBases.FoldSpaceRoots

/-! The finite maximum ranges over all vectors of a prescribed length, including vectors of zero mass. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
noncomputable section
variable {z B C : ℝ} {n k j : ℕ}

def box (m : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => (range (m+1)).biUnion (fun w => (box m n).image (List.cons w))

theorem mem_box {m : ℕ} (v : List ℕ) (h : v.sum≤m) : v ∈ box m v.length := by
  induction v with
  | nil => simp [box]
  | cons w v ih =>
    rw [List.sum_cons] at h
    rw [List.length_cons,box]
    exact mem_biUnion.mpr ⟨w,mem_range.mpr (by omega),mem_image.mpr ⟨v,ih (by omega),rfl⟩⟩

theorem box_length {m : ℕ} {v : List ℕ} (h : v ∈ box m n) : v.length=n := by
  induction n generalizing v with
  | zero => simp [box] at h;rw [h];rfl
  | succ n ih =>
    rw [box] at h
    obtain ⟨w,_,e⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp e
    rw [List.length_cons,ih hu]

theorem maximizer (hz : 0<z) (n : ℕ) :
    ∃ v : List ℕ, v.length=n ∧ 0<mass z v ∧ ∀ w : List ℕ, w.length=n → mass z w ≤ mass z v := by
  let u := List.replicate n 2
  have len : u.length=n := List.length_replicate
  have q : 0<mass z u := (pow_pos (pow_pos hz 2) n).trans_le (padding hz.le n)
  have su : u.sum=2*u.length := by
    by_contra bad
    exact q.ne' (mass_invalid z u bad)
  have mem : u ∈ box (2*n) n := by
    simpa only [len] using mem_box u su.le
  obtain ⟨v,hv,best⟩ := exists_max_image (box (2*n) n) (mass z) ⟨u,mem⟩
  have p := q.trans_le (best _ mem)
  refine ⟨v,box_length hv,p,fun w hw => ?_⟩
  by_cases e : w.sum=2*w.length
  · exact best w (by simpa only [hw] using mem_box w e.le)
  rw [mass_invalid _ _ e]
  exact p.le

def peak (z : ℝ) (n : ℕ) :=
  if h : 0<z then mass z (maximizer h n).choose else 0

theorem peak_spec (hz : 0<z) (n : ℕ) :
    0<peak z n ∧ (∀ w : List ℕ, w.length=n → mass z w ≤ peak z n) ∧
      ∃ v : List ℕ, v.length=n ∧ mass z v=peak z n := by
  rw [peak,dite_eq_left hz]
  obtain ⟨a,b,c⟩ := (maximizer hz n).choose_spec
  exact ⟨b,c,(maximizer hz n).choose,a,rfl⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
