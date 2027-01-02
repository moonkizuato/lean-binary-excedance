module
public import WordBases.FoldMixtureLabels

/-! A table of twenty-seven downward decisions in a period of sixty-two is sufficient. Its downward addresses are precisely the counts at left endpoints. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
open Finset
noncomputable section
variable {x y z p q t a b e u v C R : ℝ} {M B i j k n r m h l d s o w g : ℕ}
variable {dft U : ℕ → ℝ} {pred : ℕ → ℤ}

def bit (k : ℕ) : Bool := decide (∃ i : Fin 27, subtotal i.val=k)

def directions := periodic 62 bit

theorem subtotal_mod (m : ℕ) : subtotal (m%27)=subtotal m := by
  rw [subtotal,subtotal,Nat.mod_mod]

theorem subtotal_bound (m : ℕ) : subtotal m < 62 := by
  have b : ∀ i : Fin 27, subtotal i.val < 62 := by decide
  rw [← subtotal_mod m]
  exact b ⟨m%27,by omega⟩

theorem full_index (j : ℕ) (a : i < 27) :
    fullCount (67500+27*j+i)=62*j+subtotal i := by
  have h := full_formula (by omega : 67500 ≤ 67500+27*j+i)
  have e : subtotal (67500+27*j+i)=subtotal i := by
    unfold subtotal
    rw [show (67500+27*j+i)%27 = i%27 by omega]
  rw [e] at h
  omega

theorem directions_iff (k : ℕ) :
    directions k=true ↔ ∃ m : ℕ, 67500 ≤ m ∧ fullCount m=k := by
  rw [directions,periodic,bit,decide_eq_true_eq]
  constructor
  · rintro ⟨i,e⟩
    refine ⟨67500+27*(k/62)+i.val,by omega,?_⟩
    rw [full_index _ i.isLt,e]
    omega
  rintro ⟨m,a,rfl⟩
  refine ⟨⟨m%27,by omega⟩,?_⟩
  change subtotal (m%27)=fullCount m%62
  rw [subtotal_mod]
  have b := full_formula a
  have c := subtotal_bound m
  omega

theorem full_order (a : 67500 ≤ i) (h : i ≤ j) : fullCount i ≤ fullCount j := by
  have p := count3_mono (cells_mono h)
  rwa [begin_value a,begin_value (a.trans h)] at p

theorem between_false (a : 67500 ≤ i) (b : fullCount i < k) (c : k < fullCount (i+1)) :
    directions k=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨m,h,rfl⟩ := (directions_iff _).mp e
  rcases le_or_gt m i with t|t
  · exact b.not_ge (full_order h t)
  exact c.not_ge (full_order (by omega : 67500 ≤ i+1) t)

theorem directions_fit (a : 675000001 ≤ n) : chosen directions follow n=count3 n := by
  apply apply_rule _ a
  · intro p
    obtain ⟨m,h,r⟩ := high_label a p
    exact (directions_iff _).mpr ⟨m,h,r.symm⟩
  intro q
  obtain ⟨m,k,h,r,b,c⟩ := low_label a q
  exact ⟨k,r,between_false h b c⟩

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.Growth.Advance.Mixture
