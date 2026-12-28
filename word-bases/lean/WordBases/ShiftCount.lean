module
public import WordBases.ShiftKeys

/-! Exact decomposition of the first offset into inherited sets and
interlacing pairs with signed score of absolute value one. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

theorem first_list (q k : ℕ) :
    added 0 q k=encode q '' keys q k := by
  ext S
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨e,y,t,h,mt,my,hi,eq,d⟩ := coordinates a
    have g : Reaches e y := by
      by_contra bad
      rw [← eq] at b
      exact b (inherited h.edge hi d bad)
    obtain ⟨f,r⟩ := (arrival_iff h my mt hi).mp ⟨d,g⟩
    exact ⟨(t,y),⟨full_chain h my hi f,r⟩,(coding h y).symm.trans eq⟩
  rintro ⟨⟨t,y⟩,⟨a,b⟩,rfl⟩
  obtain ⟨mt,my,ht,hi,f⟩ := info a
  obtain ⟨e,h⟩ := split_of_cuts ht mt.injective
  obtain ⟨d,r⟩ := (arrival_iff h my mt hi).mpr ⟨f,b⟩
  rw [← coding h y]
  exact ⟨realizes h.edge hi d,Boundary.new (m:=0) r⟩

theorem first_count (q k : ℕ) : (added 0 q k).ncard=(keys q k).ncard := by
  rw [first_list,(encode_inj q k).ncard_image]

theorem cap (q k : ℕ) (i) : profile q k i<q+(k+1) := by
  cases i using Fin.addCases <;> simp only [profile,Fin.append_left,Fin.append_right] <;> omega

theorem finite_keys (q k : ℕ) : (keys q k).Finite := by
  apply Set.Finite.of_finite_image _ (encode_inj q k)
  rw [← first_list]
  exact (single_finite (cap q k) 1).subset Set.sdiff_subset

theorem count_step (m q k : ℕ) : (single (m+1) (profile q k)).ncard =
    (single m (profile q k)).ncard+(added m q k).ncard := by
  have add := Set.ncard_sdiff_add_ncard_of_subset (single_lift (cap q k) m)
    (single_finite (cap q k) (m+1))
  rw [up_injective.injOn.ncard_image] at add
  exact add.symm.trans (Nat.add_comm _ _)

theorem count (q k : ℕ) : (single 1 (profile q k)).ncard =
    (q+2*k).choose (2*k)+k*(q+2*k-1).choose (2*k)+(keys q k).ncard := by
  rw [count_step 0 q k,initial,first_count]

theorem growth (q k : ℕ) : (single 0 (profile q k)).ncard <
    (single 1 (profile q k)).ncard ↔ (keys q k).Nonempty := by
  rw [count_step 0 q k,first_count,lt_add_iff_pos_right,Set.ncard_pos (finite_keys q k)]

end WordBases.Pieces.WindowPoly.Path.Shift
