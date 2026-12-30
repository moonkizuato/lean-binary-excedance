module
public import WordBases.FoldQuartetCeiling

/-! One missing integer slot already exceeds the available error. Both end digits and the middle total are forced. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem frame_gap (h : Zone n z) (ha : 0 < a) (hk : 0 < k) :
    z^2 ≤ rate z a-SparseEnds.frame z k a := by
  rw [SparseEnds.frame,← border_sum z ha,← sum_sub_distrib]
  have e : (1,a-1) ∈ antidiagonal a := mem_antidiagonal.mpr (by simp;omega)
  refine le_trans ?_ (single_le_sum (f:=fun p => SparseEnds.border z 0 p-SparseEnds.border z k p)
    (fun p hp => sub_nonneg.mpr (border_le h.pos (by rw [mem_antidiagonal.mp hp];exact ha) k)) e)
  rw [border_eq z (by simp)]
  have b : ¬k < 1 := by omega
  simp [SparseEnds.border,move,ready,past,edge,b]
  split <;> linarith only [mul_le_mul_of_nonneg_right h.down h.pos.le]

theorem force_entry (h : Zone n z) (ha : 0 < a) (g : a ≤ i)
    (f : rate z i-entry z l i a < z^2) : a=i ∧ l=0 := by
  rw [entry_eq z l g] at f
  have e : a=i := by
    by_contra! bad
    have j : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i by omega)
    have q := SparseEnds.frame_le h.pos ha l
    unfold rate at f q
    linarith only [f,q,mul_le_mul_of_nonneg_right j (sq_nonneg z)]
  rw [← e] at f
  exact ⟨e,by by_contra! u; exact f.not_ge (frame_gap h ha (by omega))⟩

theorem force_cut (p : i < j) (g : loss s i j=0) : s=i+j+1 := by
  have c := capacity s i j
  by_contra! bad
  have t : #(Correction.core s i j) ≤ j-i-1 := by
    conv_rhs => rw [← card_range (j-i-1)]
    refine card_le_card_of_injOn
      (fun q => if s ≤ i+j then q.1-(i+1) else j-q.1) ?_ ?_
    · intro q hq
      simp only [mem_coe,Correction.core,SparseEnds.cut,mem_filter,mem_antidiagonal,
        ready,past,mem_range] at hq ⊢
      split <;> omega
    intro q hq r hr e
    simp only [mem_coe,Correction.core,SparseEnds.cut,mem_filter,mem_antidiagonal,
      ready,past] at hq hr
    dsimp only at e
    split_ifs at e <;> exact Prod.ext (by omega) (by omega)
  omega

theorem rigid (h : Zone n z) (g : Layout n i j m a c)
    (w : peak z n/z^2 ≤ product z l k i j m a s c) :
    a=i ∧ l=0 ∧ c=m ∧ k=0 ∧ s=i+j+1 := by
  have d := tiny_penalty h g w
  rw [penalty] at d
  have u := entry_le h.pos h.down g.ha l i
  have v := entry_le h.pos h.down g.hc k m
  have e : loss s i j=0 := by
    by_contra! bad
    have t : (1:ℝ) ≤ loss s i j := by exact_mod_cast (show 1 ≤ loss s i j by omega)
    linarith only [d,u,v,mul_le_mul_of_nonneg_right t (sq_nonneg z)]
  rw [e,Nat.cast_zero] at d
  obtain ⟨f,r⟩ := fits h g w
  obtain ⟨a₁,l₁⟩ := force_entry (l:=l) h g.ha f (by linarith only [d,v,sq_nonneg z])
  obtain ⟨c₁,k₁⟩ := force_entry (l:=k) h g.hc r (by linarith only [d,u,sq_nonneg z])
  exact ⟨a₁,l₁,c₁,k₁,force_cut g.hj e⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
