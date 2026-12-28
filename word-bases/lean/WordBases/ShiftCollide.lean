module
public import WordBases.ShiftOne

/-! An isolated column in a unit matrix has its nonzero entry equal
to a signed unit. Apply this also after subtracting a parallel column. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ} {i j : Fin (n+1)}

theorem isolated (u : A.det.natAbs=1) (h : ∀ r : Fin n, A r.succ i=0) :
    (A 0 i).natAbs=1 := by
  have d : A 0 i ∣ A.det := by
    rw [det_succ_column _ i]
    apply dvd_sum
    intro r _
    cases r using Fin.cases with
    | zero => exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    | succ r => rw [h,mul_zero,zero_mul];exact dvd_zero _
  have z := Int.natAbs_dvd_natAbs.mpr d
  rw [u] at z
  exact Nat.eq_one_of_dvd_one z

theorem parallel (u : A.det.natAbs=1) (ne : i≠j) (h : ∀ r : Fin n, A r.succ i=A r.succ j) :
    (A 0 i-A 0 j).natAbs=1 := by
  let D := A.updateCol i fun r => A r i+(-1:ℤ) • A r j
  have a : D.det.natAbs=1 := by rw [show D.det=A.det from det_updateCol_add_smul_self _ ne _,u]
  have b : ∀ r : Fin n, D r.succ i=0 := by intro r;simp [D,h]
  simpa [D,sub_eq_add_neg] using isolated a b

theorem distance (pa : 0<a) (pb : 0<b) (ha : a≤n) (hb : b≤n) :
    (coeff n a-coeff n b).natAbs≠1 := by
  by_cases big : 3≤n
  · have g := Edge.choose_gap big ha hb
    have l := Nat.choose_pos ha
    have r := Nat.choose_pos hb
    have ca := Int.natAbs_eq_iff.mp (coeff_abs n a)
    have cb := Int.natAbs_eq_iff.mp (coeff_abs n b)
    omega
  interval_cases n <;> interval_cases a <;> interval_cases b <;> decide

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

theorem unique_cut (h : Split e t) (hy : StrictMono y) (u : (border q y t).det.natAbs=1)
    {r i j} (a : t i ∈ interval y r) (b : t j ∈ interval y r) : i=j := by
  by_contra ne
  have pos (l) : 0<t l := (mem_Icc.mp (h.cut l)).1
  have same (l : Fin (k+1)) : border q y t l.succ i.succ=border q y t l.succ j.succ := by
    rw [indicators q y pos,indicators q y pos]
    by_cases eq : l=r
    · simp [eq,a,b]
    simp [show t i ∉ interval y l from fun c => eq (unique_location hy c a),
      show t j ∉ interval y l from fun c => eq (unique_location hy c b)]
  have z := parallel u (fun e => ne (Fin.succ_injective _ e)) same
  rw [top_coeff _ _ pos,top_coeff _ _ pos] at z
  exact distance (pos i) (pos j) (mem_Icc.mp (h.cut i)).2 (mem_Icc.mp (h.cut j)).2 z

end WordBases.Pieces.WindowPoly.Path.Shift
