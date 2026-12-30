module
public import WordBases.FoldEndsBalance

/-! A strict loss at every interior positive site in the light regime. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
open Finset
noncomputable section
variable {z x y B : ℝ} {i j a b w k n d q r s : ℕ} {v : List ℕ}

theorem interior (hz : 0 < z) (ha : 0 < a) (hw : 0 < w) (hv : 0 < v.sum)
    (room : Room z (total z a (w+v.sum)))
    (bound : side z a * energy z (i+1) (s+w) v ≤ z^2*(total z a v.sum)^2) :
    side z a * energy z i s (w::v) < z^2*(total z a (w+v.sum))^2 := by
  have h := (room.saving hz ha hw hv).2
  have p := (price_spec hz hw).1
  have g := total_ge z ha hv
  have k := pow_lt_pow_left₀ h (mul_pos p g).le (show (2:ℕ) ≠ 0 by decide)
  calc
    _ ≤ side z a * (price z w ^ 2 * energy z (i+1) (s+w) v) :=
      mul_le_mul_of_nonneg_left (step hz hw i s v) (side_pos z ha).le
    _ = price z w ^ 2 * (side z a * energy z (i+1) (s+w) v) := mul_left_comm ..
    _ ≤ price z w ^ 2 * (z^2*(total z a v.sum)^2) :=
      mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = z^2 * (price z w * total z a v.sum)^2 := by ring
    _ < _ := mul_lt_mul_of_pos_left k (pow_pos hz _)

open Moment

theorem count_skip (i : ℕ) (v : List ℕ) :
    occupied (List.replicate i 0 ++ v) = occupied v := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ,occupied,ih]

theorem count_pos (h : 0 < v.sum) : 0 < occupied v := by
  obtain ⟨i,w,u,hw,rfl⟩ := tail_pos v h
  rw [count_skip,occupied,ite_eq_right hw.ne']
  omega

theorem suffix (hz : 0 < z) (ha : 0 < a) (hv : 0 < v.sum)
    (room : Room z (total z a v.sum) ∨ occupied v ≤ 1) (e : s+v.sum=n+n) (g : i+v.length=n) :
    side z a * energy z i s v ≤ z^2*(total z a v.sum)^2 ∧
    (side z a * energy z i s v = z^2*(total z a v.sum)^2 → Single a v) := by
  induction v generalizing s i with
  | nil => simp at hv
  | cons w v ih =>
    rw [List.sum_cons] at hv room e ⊢
    rw [List.length_cons] at g
    by_cases h : w=0
    · subst w
      simp only [occupied,ite_true,zero_add] at hv room e ⊢
      have r := ih hv room e (show i+1+v.length=n by omega)
      rw [show energy z i s (0::v)=energy z (i+1) s v by simp only [energy,flow_zero]]
      exact ⟨r.1,fun he => (r.2 he).zero⟩
    have hw : 0 < w := by omega
    by_cases x : v.sum=0
    · rw [x,Nat.add_zero,zero_tail x]
      exact terminal hz ha hw (show s+w=n+n by omega) (by omega)
    have hx : 0 < v.sum := by omega
    have hr := room.resolve_right (by
      rw [occupied,ite_eq_right hw.ne']
      have := count_pos hx
      omega)
    have r := ih hx (Or.inl (hr.saving hz ha hw hx).1) (show s+w+v.sum=n+n by omega)
      (show i+1+v.length=n by omega)
    have strict := interior hz ha hw hx hr r.1
    exact ⟨strict.le,fun he => (strict.ne he).elim⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.SparseEnds
