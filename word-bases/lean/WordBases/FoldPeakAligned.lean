module
public import WordBases.FoldPeakGeneral

/-! The exceptional triple cannot extend by a leading two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
open Finset
noncomputable section
variable {z : ℝ} {i a b w x y k n d q r : ℕ} {v : List ℕ}

theorem no_extension (h : Zone z) (i : ℕ) :
    out z i i 2 [3,0,3] < z^2*A z 2 := by
  have p := out_three (pair h 0 3) h (le_refl i)
  simp [cap,D] at p
  exact p.trans_lt (mul_lt_mul_of_pos_left (by linarith [h.two,h.upper]) (pow_pos h.pos _))

theorem aligned (h : Bound z v) (hz : Zone z) (hv : 3 ≤ v.length)
    (eq : flow z i i i (w::v)=A z (v.length+1)) :
    w::v = List.replicate (v.length+1) 2 := by
  have p := (general h hz (le_refl i) le_rfl w hv).2 eq
  rw [split_two z _ le_rfl le_rfl p] at eq
  have e := h.out_le hz (le_refl i) (show 2 ≤ 2+(i-i) by omega) (by omega)
  rw [cap_le z (by omega),D_eq z (by omega),show v.length+1-2=v.length-1 by omega] at e
  have r : A z (v.length+1) = z^2*(A z v.length + 2*A z (v.length-1)) := by
    obtain ⟨n,q⟩ := Nat.exists_eq_add_of_le' (show 1≤v.length by omega)
    rw [q,show n+1-1=n by omega,A]
  rw [r] at eq
  have t := h.ready (i+1) (i+1) (i+1) le_rfl le_rfl
  have g := mul_le_mul_of_nonneg_left t.weak (sq_nonneg z)
  have f := t.weak.eq_or_lt.resolve_right (fun q => by
    linarith [mul_lt_mul_of_pos_left q (pow_pos hz.pos 2)])
  rcases t.aligned rfl rfl f with u|⟨_,rfl⟩
  · rw [List.replicate_succ,show w=2 by omega]
    exact congrArg (List.cons 2) u
  have s : out z i i 2 [3,0,3] = z^2*A z 2 := by
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub] at eq g e
    linarith
  exact ((no_extension hz i).ne s).elim

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.FiniteTilt
