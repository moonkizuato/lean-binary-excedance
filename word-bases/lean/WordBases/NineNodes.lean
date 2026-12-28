module
public import WordBases.NineCover

/-! A finite node pool valid simultaneously for every offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Nine
open SequenceProofs RisingRows RowPoly Finset
open Eight (profile feasible)
variable {m : ℕ} {W : Fin 8 → ℕ}

private theorem label_eq {u v t s : ℕ} (e : letter u t=letter v s) : u=v := by
  have h := congrArg wt e
  rw [letter_weight,letter_weight] at h
  have a := letter_coeff u t 0 (Nat.zero_le _)
  have b := letter_coeff v s 0 (Nat.zero_le _)
  rw [e,h,b] at a
  simpa using a.symm

private theorem cap (unit : (Tiles.diagonal m W).det^2=1) (w : ∀ i, wt (W i)=raised m profile i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1)) (i : Fin 8) (b : profile i=7)
    (t : ℕ) (e : W i=readNode m (profile i,t)) : t ≤ 15 := by
  have front : ∀ i, i.val < 4 → profile i < 5 := by decide +kernel
  have tail : ∀ i, 4 ≤ i.val → profile i+1=4+4 := by decide +kernel
  obtain ⟨k,inj,dvd,v⟩ := heavy_extraction (s:=4) (q:=4) feasible front tail unit w small
  have hi : volume k ≤ 1680 := by
    rw [show windowCost 4 (4-(5-4)) 4=1680 by decide +kernel] at dvd
    exact Nat.le_of_dvd (by decide) dvd
  have lo : 4 ≤ i.val := by
    by_contra! low
    have := front i low
    omega
  let j : Fin 4 := ⟨i.val-4,by omega⟩
  have eq : afterLight 4 j=i := Fin.ext (show i.val-4+4=i.val by omega)
  have u := v j
  rw [eq] at u
  have a : k j=t-1 := label_eq (u.symm.trans e)
  by_contra! bad
  have f := (Nat.choose_le_choose 4 (show 16 ≤ k j+1 by omega)).trans
    ((volume_bounds_node inj j).trans hi)
  exact (show ¬(16:ℕ).choose 4 ≤ 1680 by decide) f

theorem group (i : Fin 8) : profile i=1 ∨ profile i=4 ∨ profile i=7 :=
  (show ∀ j, profile j=1 ∨ profile j=4 ∨ profile j=7 by decide +kernel) i

private theorem small_pool (t : ℕ) (p : 0<t) (d : t ∣ modulus (1+1)) : (1,t) ∈ lights := by
  rw [show modulus (1+1)=2 by decide +kernel] at d
  have b := Nat.le_of_dvd (by decide) d
  exact (show ∀ j : Fin 3, 0<j.val → (1,j.val) ∈ lights by decide +kernel) ⟨t,by omega⟩ p

private theorem mid_pool (t : ℕ) (p : 0<t) (d : t ∣ modulus (4+1)) : (4,t) ∈ middle := by
  rw [show modulus (4+1)=60 by decide +kernel] at d
  have b := Nat.le_of_dvd (by decide) d
  exact (show ∀ j : Fin 61, 0<j.val → j.val ∣ 60 → (4,j.val) ∈ middle by
    decide +kernel) ⟨t,by omega⟩ p d

private theorem big_pool (t : ℕ) (p : 0<t) (d : t ∣ modulus (7+1)) (b : t≤15) :
    (7,t) ∈ heavy := by
  rw [show modulus (7+1)=840 by decide +kernel] at d
  exact (show ∀ j : Fin 16, 0<j.val → j.val ∣ 840 → (7,j.val) ∈ heavy by
    decide +kernel) ⟨t,by omega⟩ p d

theorem all_tags (unit : (Tiles.diagonal m W).det^2=1) (w : ∀ i, wt (W i)=raised m profile i)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1)) :
    ∃ tag : Fin 8 → Node, Function.Injective tag ∧ (∀ i, tag i ∈ pool) ∧
      (∀ i, (tag i).1=profile i) ∧ (∀ i, W i=readNode m (tag i)) ∧
      (∀ i, ordinary m W i=nodeRow (tag i)) ∧ (ordinary m W).det^2=1 := by
  have top (i) : wt (W i)<m+8 := by rw [w,raised];have := feasible.2 i;omega
  choose t hi using fun i => node_data unit top small i (profile i) (w i)
  refine ⟨fun i => (profile i,t i),?_,?_,fun _ => rfl,fun i => (hi i).2.2.1,
    fun i => (hi i).2.2.2,(same_det m W top).trans unit⟩
  · intro i j h
    exact unit_rows_injective unit (((hi i).2.2.1.trans (congrArg (readNode m) h)).trans
      (hi j).2.2.1.symm)
  intro i
  obtain ⟨p,d,e,_⟩ := hi i
  simp only [pool,List.mem_append]
  rcases group i with b|b|b
  · rw [b] at d ⊢
    exact Or.inl (Or.inl (small_pool _ p d))
  · rw [b] at d ⊢
    exact Or.inl (Or.inr (mid_pool _ p d))
  rw [b] at d ⊢
  exact Or.inr (big_pool _ p d (cap unit w small i b _ e))

end WordBases.Pieces.WindowPoly.Nine
