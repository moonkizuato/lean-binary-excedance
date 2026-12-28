module

public import WordBases.Coordinates
public import WordBases.Infinite

/-! A verified lower bound. No converse is asserted here. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows

abbrev Four := ℕ × ℕ × ℕ × ℕ

def family4 (q : Four) : Fin 4 → ℕ := ![q.1,q.2.1,q.2.2.1,q.2.2.2]

def examples4 : List Four :=
  [
   (0,1,3,7), (0,1,7,11), (0,3,5,7), (0,3,7,13),
   (0,5,7,11), (0,5,7,13), (0,5,7,25), (0,5,11,13),
   (0,7,9,22), (0,7,9,38), (0,7,11,13), (0,7,13,21),
   (0,9,11,13), (0,11,13,21), (0,11,13,41), (0,19,21,25),
   (0,19,21,97), (0,19,25,273), (1,2,3,7), (1,2,7,11),
   (1,3,6,7), (1,3,7,14), (1,6,7,11), (1,7,11,14),
   (2,3,5,7), (2,3,6,7), (2,3,7,12), (2,3,7,13),
   (2,3,25,44), (2,5,6,7), (2,5,7,11), (2,5,7,13),
   (2,5,7,25), (2,5,11,13), (2,6,7,11), (2,6,7,21),
   (2,7,11,12), (2,7,11,13), (2,7,13,21), (2,9,11,13),
   (2,11,13,21), (2,11,13,41), (2,19,21,25), (2,19,21,97),
   (2,19,25,273), (3,5,6,7), (3,5,7,14), (3,6,7,10),
   (3,6,7,13), (3,6,7,14), (3,6,7,82), (3,6,7,146),
   (3,6,13,14), (3,7,10,44), (3,7,13,14), (3,7,14,22),
   (3,13,14,22), (3,13,14,26), (3,13,14,50), (4,5,6,7),
   (4,5,7,26), (5,6,7,10), (5,6,7,11), (5,6,7,13),
   (5,6,7,14), (5,6,7,20), (5,6,7,25), (5,6,7,82),
   (5,6,7,146), (5,6,11,13), (5,6,13,14), (5,7,8,22),
   (5,7,11,14), (5,7,13,14), (5,7,14,22), (5,7,14,25),
   (5,11,13,14), (5,13,14,22), (5,13,14,26), (5,13,14,50),
   (5,25,44,276), (6,7,10,11), (6,7,10,21), (6,7,11,13),
   (6,7,11,14), (6,7,11,82), (6,7,11,146), (6,7,13,21),
   (6,7,14,21), (6,7,21,82), (6,7,21,146), (6,9,11,13),
   (6,11,13,14), (6,11,13,21), (6,11,13,41), (6,13,14,21),
   (6,19,21,25), (6,19,21,97), (6,19,25,273), (7,9,10,12),
   (7,9,10,48), (7,9,12,136), (7,10,11,44), (7,11,13,14),
   (7,11,14,22), (7,12,14,69), (7,13,14,21), (7,14,21,22),
   (9,11,13,14), (9,12,13,14), (9,13,14,48), (11,12,13,14),
   (11,12,13,28), (11,13,14,21), (11,13,14,22), (11,13,14,26),
   (11,13,14,41), (11,13,14,50), (11,13,26,28), (11,13,28,44),
   (11,14,26,49), (13,14,21,22), (13,14,21,26), (13,14,21,50),
   (14,19,21,25), (14,19,21,97), (14,19,25,273), (21,25,26,28),
   (25,35,38,74), (41,42,44,49)]

def volume (X : Fin 4 → ℕ) : ℤ :=
  let W := blockMatrix X
  let u (i : Fin 4) := W i 1 - W 0 1
  let v (i : Fin 4) := W i 2 - W 0 2
  let w (i : Fin 4) := W i 3 - W 0 3
  u 1 * (v 2 * w 3 - v 3 * w 2) - v 1 * (u 2 * w 3 - u 3 * w 2) +
    w 1 * (u 2 * v 3 - u 3 * v 2)

theorem volume_eq (X : Fin 4 → ℕ) : (blockMatrix X).det = volume X := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  let W := blockMatrix X
  have z (i : Fin 4) : W i 0 = 1 := by
    change (B (X i) 1 : ℤ) = 1
    rw [B_one,Nat.cast_one]
  unfold volume
  simp only [Fin.val_zero, Fin.val_one, show (2:Fin 4).val = 2 by rfl,
    show (3:Fin 4).val = 3 by rfl,
    show (0:Fin 3).succ = 1 by rfl, show (1:Fin 3).succ = 2 by rfl,
    show (2:Fin 3).succ = 3 by rfl,
    show (0:Fin 4).succAbove 0 = 1 by rfl,
    show (0:Fin 4).succAbove 1 = 2 by rfl,
    show (0:Fin 4).succAbove 2 = 3 by rfl,
    show (1:Fin 4).succAbove 0 = 0 by rfl,
    show (1:Fin 4).succAbove 1 = 2 by rfl,
    show (1:Fin 4).succAbove 2 = 3 by rfl,
    show (2:Fin 4).succAbove 0 = 0 by rfl,
    show (2:Fin 4).succAbove 1 = 1 by rfl,
    show (2:Fin 4).succAbove 2 = 3 by rfl,
    show (3:Fin 4).succAbove 0 = 0 by rfl,
    show (3:Fin 4).succAbove 1 = 1 by rfl,
    show (3:Fin 4).succAbove 2 = 2 by rfl]
  have z' (i : Fin 4) : blockMatrix X i 0 = 1 := z i
  simp only [z']
  ring

private def small (q : Four) : Prop :=
  (∀ i, wt (family4 q i) < 4) ∧ (volume (family4 q))^2 = 1

set_option maxHeartbeats 8000000 in
private theorem examples4_ok : ∀ q ∈ examples4, small q := by
  unfold small
  decide +kernel

theorem examples4_unit {q : Four} (h : q ∈ examples4) :
    Sharp.IsUnitFamily (family4 q) := by
  rw [unit_iff_blocks, volume_eq]
  exact examples4_ok q h

set_option maxHeartbeats 8000000 in
theorem examples4_count : examples4.length = 130 ∧
    (examples4.map (fun q => codes (family4 q))).Nodup := by
  decide +kernel

end WordBases
