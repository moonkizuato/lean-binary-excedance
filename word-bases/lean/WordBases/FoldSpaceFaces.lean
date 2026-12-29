module
public import WordBases.FoldSpaceGeometry

/-! One estimate for a row of the transfer and for a row of its transpose. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {z B : K} {n m i a b w s x y l r : ℕ}

variable {ι : Type*}

theorem face (t : Finset ι) (C : Prop) [Decidable C] (D E : ι → Prop)
    [DecidablePred D] [DecidablePred E] (n : ℕ) {u v : K}
    (hz : 0≤z) (hu : 0≤u) (hv : 0≤v)
    (dense : C → #(t.filter D) ≤ n)
    (singles : #(t.filter E) ≤ if C then 2 else 1)
    (change : ∀ j, E j → (C ↔ ¬D j)) :
    (∑ j ∈ t, ((if C ∧ D j then z^2 else 0)+(if E j then z else 0))*
      (if D j then u else v)) ≤ if C then core n z u v else z*u := by
  simp only [add_mul,sum_add_distrib]
  have h : (∑ j ∈ t, (if E j then z else 0)*(if D j then u else v)) =
      (#(t.filter E) : K) * (z * (if C then v else u)) := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    refine sum_congr rfl (fun j hj => ?_)
    by_cases e : E j
    · simp [e,change j e]
    · simp [e]
  rw [h]
  by_cases c : C
  · rw [ite_eq_left c] at singles
    rw [ite_eq_left c,ite_eq_left c,core]
    refine add_le_add ?_ ?_
    · calc
        _ = (#(t.filter D) : K)*(z^2*u) := by
          rw [← nsmul_eq_mul,← sum_const,sum_filter]
          exact sum_congr rfl (fun j _ => by by_cases d : D j <;> simp [c,d])
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (dense c))
            (mul_nonneg (sq_nonneg z) hu)
    · rw [mul_assoc]
      have p : (#(t.filter E) : K) ≤ 2 := by simpa using (Nat.cast_le (α:=K)).mpr singles
      exact mul_le_mul_of_nonneg_right p (mul_nonneg hz hv)
  · rw [ite_eq_right c] at singles
    have p : (#(t.filter E) : K) ≤ 1 := by simpa using (Nat.cast_le (α:=K)).mpr singles
    simp only [c,false_and,ite_false,zero_mul,sum_const_zero,zero_add]
    exact mul_le_of_le_one_left (mul_nonneg hz hu) p

def move (z : K) (i : ℕ) (p q : State) :=
  (if ready i p ∧ past i q then z^2 else 0)+(if edge i p q then z else 0)

theorem move_nn (h : 0≤z) (i p q) : 0≤move z i p q := by
  unfold move
  split_ifs <;> positivity

theorem row_bound {p : State} (hp : p ∈ antidiagonal s)
    {u v : K} (hz : 0≤z) (hu : 0≤u) (hv : 0≤v) (i w : ℕ) :
    (∑ q ∈ antidiagonal (s+w), move z i p q*(if past i q then u else v)) ≤
      if ready i p then core (cols i s w) z u v else z*u :=
  face _ _ _ (edge i p) _ hz hu hv (fun h => outgoing hp h w) (singles_out ..)
    (fun _ h => toggle h)

theorem col_bound {q : State} (hq : q ∈ antidiagonal (s+w))
    {u v : K} (hz : 0≤z) (hu : 0≤u) (hv : 0≤v) (i : ℕ) :
    (∑ p ∈ antidiagonal s, move z i p q*(if ready i p then u else v)) ≤
      if past i q then core (rows i s w) z u v else z*u := by
  have h := face (antidiagonal s) (past i q) (ready i) (fun p => edge i p q)
    (rows i s w) hz hu hv (incoming hq) (singles_in ..) (fun p e => by
      unfold edge at e
      unfold ready past
      omega)
  simpa only [move,and_comm] using h

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
