module
public import WordBases.GoldenCount

/-! The location of the outside endpoint separates all splits at the same height. The bound thus adds over different counts of exterior cells. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

open scoped Classical

noncomputable def locate (A : ℕ) (p : Pair k) : ℕ :=
  if h : ∃ i, p.2 i=A then h.choose.val else 0

theorem locate_eq {p : Pair k} (h : p∈keys q k) (i : Fin (k+1)) (y : p.2 i=A) :
    locate A p=i.val := by
  let l : ∃ i, p.2 i=A := ⟨i,y⟩
  rw [locate,dite_eq_left l]
  exact congrArg Fin.val ((info h.1).2.1.injective (l.choose_spec.trans y.symm))

theorem pinned {z : Codes m d} (h : z∈domain t m d) (dim : q+(splitSize m d+1)=row t) :
    locate (start t) (keyOf t m d z) = m := by
  let i := ((((Fin.last m).castAdd 4).castAdd (d+1+(d+1))).castAdd 2).castAdd (m+1)
  have a := (bounds t).1
  have right := (outer_span (show 0<start t by omega) h.1).right (Fin.last m) rfl
  have y : (keyOf t m d z).2 (i.castAdd 1)=start t := by
    simp only [keyOf,pack,shell,asPair,i,glue,Fin.append_left]
    exact right
  exact locate_eq (hits h dim) _ y

noncomputable def group (t q k m : ℕ) : Finset (Pair k) :=
  (finite_keys q k).toFinset.filter (fun p => locate (start t) p=m)

theorem group_le (t q k r : ℕ) :
    (∑ m ∈ range r, #(group t q k m))≤(added 0 q k).ncard := by
  rw [first_count,Set.ncard_eq_toFinset_card _ (finite_keys q k)]
  let S := (finite_keys q k).toFinset
  have eq (m) : #(group t q k m)=∑ p ∈ S, if locate (start t) p=m then 1 else 0 := by
    simp only [sum_boole,Nat.cast_id]
    rfl
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ S, 1 := by
      refine sum_le_sum (fun p _ => ?_)
      rw [sum_ite_eq]
      split <;> decide
    _ = _ := by simp [S]

theorem group_lower (dim : q+(splitSize m d+1)=row t) :
    weightAt t m d ≤ #(group t q (splitSize m d) m) := by
  rw [← fiber,← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (finite_toSet _)
  rintro _ ⟨z,h,rfl⟩
  exact mem_filter.mpr ⟨(finite_keys q _).mem_toFinset.mpr (hits h dim),pinned h dim⟩

theorem diagonal (dim : q+(2*w+11)=row t) :
    (∑ m ∈ range (w+1), weightAt t m (w-m))≤(added 0 q (2*w+10)).ncard := by
  apply le_trans _ (group_le t q _ (w+1))
  refine sum_le_sum (fun m hm => ?_)
  rw [mem_range] at hm
  have e : splitSize m (w-m)=2*w+10 := by rw [splitSize_eq];omega
  have u := group_lower (show q+(splitSize m (w-m)+1)=row t by rw [e];exact dim)
  rwa [e] at u

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
