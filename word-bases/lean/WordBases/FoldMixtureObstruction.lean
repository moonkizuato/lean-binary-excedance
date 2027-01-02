module
public import WordBases.FoldMixtureRemainder

/-! A multiple of any period not divisible by sixty-two hits a forced upward address. It would have to agree with the downward decision at zero. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def Attains (p M : ℕ) : Prop :=
  ∃ (table : ℕ → Bool) (f : ℕ → ℝ),
    Fits (chosen (periodic p table) f) M ∧ variation f M=variation follow M

theorem multiple_fits (d : 62 ∣ k) (M : ℕ) : Attains k M := by
  have a : periodic k directions=directions := by
    funext i
    rw [periodic,directions,periodic,periodic,Nat.mod_mod_of_dvd i d]
  refine ⟨directions,follow,?_,rfl⟩
  rw [a]
  exact fun _ h _ => directions_fit h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness_classes :
    ∀ t : Fin 62, 0 < t.val →
      ∃ r : Fin 32, (t.val*r.val)%62=6 ∨ (t.val*r.val)%62=31 := by decide

theorem conflict_number (h : ¬62 ∣ k) :
    ∃ j : ℕ, j ≤ k/2 ∧ (k ∣ 62*j+6 ∨ k ∣ 62*j+31) := by
  have e : 0 < k%62 := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero h)
  obtain ⟨r,d⟩ := witness_classes ⟨k%62,by omega⟩ e
  change k%62*r.val%62=6 ∨ k%62*r.val%62=31 at d
  rw [Nat.mod_mul_mod] at d
  have a := Nat.mul_le_mul_left k (by omega : r.val ≤ 31)
  have b : k ∣ k*r.val := dvd_mul_right _ _
  refine ⟨k*r.val/62,by omega,?_⟩
  rcases d with d|d
  · left
    rwa [show 62*(k*r.val/62)+6=k*r.val by omega]
  right
  rwa [show 62*(k*r.val/62)+31=k*r.val by omega]

theorem pattern_conflict {table : ℕ → Bool} (h : 67500 ≤ i) (e : endBlock i ≤ M)
    (d : k ∣ fullCount (i+1)-1)
    (q : Fits (chosen (periodic k table) dft) M)
    (v : variation dft M ≤ variation follow M) : False := by
  have a := (forced_bits _ le_rfl ((stops_order h).trans e) q v).1
  have b := (forced_bits _ h e q v).2
  rw [periodic,show fullCount 67500=0 by simp [fullCount],Nat.zero_mod] at a
  rw [periodic,Nat.mod_eq_zero_of_dvd d,a] at b
  contradiction

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
