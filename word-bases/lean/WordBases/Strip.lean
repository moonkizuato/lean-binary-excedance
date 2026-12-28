module
public import WordBases.Finish
public import WordBases.Sizes

/-! A final equal-weight triple at offset at most three is forced to be
one of the seven uniform triples, with the offset appended in ones. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows Finset Multiplicity
open scoped ENat
variable {j r m n : ℕ}

theorem next_one (x k : ℕ) :
    appendOnes x (k+1) = 2*appendOnes x k+1 := by
  have pos : 0 < 2^k*(x+1) := by positivity
  unfold appendOnes
  rw [pow_succ',mul_assoc]
  omega

private theorem pad_to_five (d : ℕ) (height : j+d=3) (checked : cleared = true)
    (wr : wt r = j+2) (wm : wt m = j+2) (wn : wt n = j+2)
    (u : minor (j+2) r m n ^ 2 = 1) :
    ∃ t, wt t = 2 ∧ r = appendOnes t j := by
  induction d generalizing j r m n with
  | zero =>
    have k : j=3 := by omega
    subst j
    obtain ⟨t,ht,eq⟩ := strip_first checked wr wm wn u
    refine ⟨t,ht,?_⟩
    rw [eq,appendOnes]
    omega
  | succ d ih =>
    have a : wt (2*r+1) = j+1+2 := by rw [wt_odd,wr]
    have b : wt (2*m+1) = j+1+2 := by rw [wt_odd,wm]
    have c : wt (2*n+1) = j+1+2 := by rw [wt_odd,wn]
    have w : minor (j+1+2) (2*r+1) (2*m+1) (2*n+1) ^ 2 = 1 := by
      rw [minor_append wr.le wm.le wn.le,u]
    obtain ⟨t,ht,e⟩ := ih (by omega) a b c w
    rw [next_one] at e
    exact ⟨t,ht,by omega⟩

private theorem rotation (r m n h : ℕ) : minor h m n r = minor h r m n := by
  unfold minor vol pos neg
  push_cast
  ring

theorem oriented (j : ℕ) (W : Fin 3 → ℕ) :
    (Tiles.diagonal j W).det = -minor (j+2) (W 0) (W 1) (W 2) := by
  simp [Tiles.diagonal,Matrix.det_fin_three,minor,vol,pos,neg,rowAt]
  ring

theorem lift_minor {W : Fin 3 → ℕ} (wt2 : ∀ i, wt (W i) ≤ 2) (j : ℕ) :
    (Tiles.diagonal j (fun i => appendOnes (W i) j)).det = (blockMatrix W).det := by
  induction j with
  | zero =>
    have z (x : ℕ) : appendOnes x 0 = x := by simp [appendOnes]
    simp only [z,Tiles.diagonal,blockMatrix,Nat.zero_add]
  | succ j ih =>
    rw [oriented] at ih ⊢
    simp only [next_one]
    have b (i : Fin 3) : wt (appendOnes (W i) j) ≤ j+2 := by
      rw [wt_append]; have := wt2 i; omega
    rw [minor_append (b _) (b _) (b _),ih]

theorem strip_triple (checked : cleared = true) (small : j ≤ 3) (Y : Fin 3 → ℕ)
    (wy : ∀ i, wt (Y i) = j+2) (unit : (Tiles.diagonal j Y).det ^ 2 = 1) :
    ∃ Z : Fin 3 → ℕ, Sharp.IsUnitFamily Z ∧
      (∀ i, wt (Z i) = 2) ∧ Y = fun i => appendOnes (Z i) j := by
  have h := unit
  rw [oriented,neg_sq] at h
  have each (i : Fin 3) : ∃ x, wt x = 2 ∧ Y i = appendOnes x j := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact pad_to_five (3-j) (by omega) checked (wy 0) (wy 1) (wy 2) h
    · apply pad_to_five (3-j) (by omega) checked (wy 1) (wy 2) (wy 0)
      rw [rotation (Y 0),h]
    · apply pad_to_five (3-j) (by omega) checked (wy 2) (wy 0) (wy 1)
      rw [rotation (Y 1),rotation (Y 0),h]
  choose Z wt2 e using each
  refine ⟨Z,(unit_iff_blocks Z).mpr ⟨fun i => by rw [wt2]; decide,?_⟩,wt2,funext e⟩
  rw [funext e,lift_minor (fun i => (wt2 i).le)] at unit
  exact unit

end Window
end WordBases
