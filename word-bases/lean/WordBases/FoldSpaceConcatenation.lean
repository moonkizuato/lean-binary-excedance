module
public import WordBases.FoldSpaceCriterion

/-! Translation of the two endpoints and concatenation of prescribed sum vectors. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {z B : K} {k n m : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem translate (z : K) (c i a b : ℕ) (v : List ℕ) :
    flow z (c+i) (c+a) (c+b) v=flow z i a b v := by
  induction v generalizing i a b with
  | nil => simp [flow_nil]
  | cons w v ih =>
    rw [flow_cons,flow_cons]
    exact sum_congr rfl (fun x _ => by
      simp only [exitWeight,fits,Nat.add_assoc,Nat.add_le_add_iff_left,
        Nat.add_lt_add_iff_left,ih])

theorem append_flow (hz : 0≤z) (v u : List ℕ) (i a b : ℕ) :
    flow z i a b v*mass z u ≤ flow z i a b (v++u) := by
  induction v generalizing i a b with
  | nil =>
    rw [List.nil_append,flow_nil]
    split
    · next e =>
      obtain ⟨rfl,rfl⟩ := e
      rw [one_mul,mass_flow]
      exact (by simpa using (translate z _ 0 0 0 u).symm.le)
    · rw [zero_mul];exact flow_nn hz ..
  | cons w v ih =>
    rw [List.cons_append,flow_cons,flow_cons,sum_mul]
    refine sum_le_sum (fun x _ => ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left (ih ..)
    unfold exitWeight
    split
    · exact pow_nonneg hz _
    · exact le_rfl

theorem concatenate (hz : 0≤z) (v u : List ℕ) :
    mass z v * mass z u ≤ mass z (v++u) := by
  rw [mass_flow z v,mass_flow z (v++u)]
  exact append_flow hz ..

theorem padding (hz : 0≤z) (n : ℕ) : (z^2)^n ≤ mass z (List.replicate n 2) := by
  induction n with
  | zero => simp [mass_flow,flow_nil]
  | succ n ih =>
    have h : mass z [2]=z^2 := by
      rw [mass_flow,at_last _ (le_refl 0) (le_refl 0) (by decide : 2=0-0+(0-0)+1+1)]
    rw [List.replicate_succ,pow_succ']
    have r := concatenate hz [2] (List.replicate n 2)
    rw [h] at r
    exact le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) r

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
