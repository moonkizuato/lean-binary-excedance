module
public import WordBases.FoldMixturePeriods

/-! A small certificate supplies one pair of conflicting rises for each positive period below sixty-two. The kernel checks the addresses and the ranges. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def address (i : ℕ) := 62*(i/27)+subtotal i

theorem index_address (i : ℕ) : fullCount (67500+i)=address i := by
  have a := full_formula (show 67500 ≤ 67500+i by omega)
  have b : subtotal (67500+i)=subtotal i := by
    unfold subtotal
    rw [show (67500+i)%27=i%27 by omega]
  rw [b] at a
  unfold address
  omega

def clash (p : ℕ) : ℕ × ℕ :=
  ([(0,0),(0,0),(0,2),(0,1),(1,2),(0,4),(0,2),(0,9),(0,3),(2,5),
    (0,4),(1,5),(3,8),(0,5),(3,9),(0,6),(10,2),(0,7),(4,11),(0,8),
    (2,10),(0,9),(1,10),(2,11),(0,10),(1,11),(3,14),(0,11),(3,15),(0,12),
    (16,2),(0,13),(4,17),(0,14),(2,16),(0,15),(1,16),(2,17),(0,16),(1,17),
    (3,20),(0,17),(3,21),(0,18),(22,2),(0,19),(10,29),(0,20),(2,22),(0,21),
    (1,22),(25,2),(0,22),(29,5),(0,23),(2,25),(0,24),(1,25),(3,28),(0,25),
    (29,2),(0,26)][p]?).getD (0,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem check_clashes : ∀ p : Fin 62, 0 < p.val →
    (clash p.val).1 < 30 ∧ (clash p.val).2 < 30 ∧
    address (clash p.val).1%p.val=(address ((clash p.val).2+1)-1)%p.val := by decide

theorem last_turn : endBlock 67529=675580128 := by decide

theorem short_obstruction (h : 675580128 ≤ M) (p : 0 < k) (q : k < 62) :
    ¬ Attains k M := by
  rintro ⟨table,f,t,v⟩
  obtain ⟨a,b,c⟩ := check_clashes ⟨k,q⟩ p
  change (clash k).1 < 30 at a
  change (clash k).2 < 30 at b
  change address (clash k).1%k=(address ((clash k).2+1)-1)%k at c
  have e (i : ℕ) (r : i < 30) := forced_bits _
    (show 67500 ≤ 67500+i by omega)
    ((stops_order (by omega : 67500+i ≤ 67529)).trans (last_turn.le.trans h)) t v.le
  have l := (e _ a).1
  have u := (e _ b).2
  rw [periodic,index_address,c] at l
  rw [periodic,Nat.add_assoc,index_address,l] at u
  exact Bool.noConfusion u

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
