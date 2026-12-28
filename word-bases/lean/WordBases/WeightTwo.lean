module
public import WordBases.ThreeComplete

/-! Reading the scalar data directly from the one-zero words. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Polynomial Finset
variable {m n : ℕ}

def nodeWord (h t : ℕ) := letter (t-1) (h-(t-1))

noncomputable def backwards (m : ℕ) (W : Fin n → ℕ) :=
  (ordinary m W).submatrix id Fin.revPerm

theorem backwards_unit {W : Fin n → ℕ} (d : (Tiles.diagonal m W).det^2=1)
    (top : ∀ i, wt (W i)<m+n) : (backwards m W).det^2=1 := by
  rw [backwards,Matrix.det_permute',mul_pow,same_det m W top,d]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=n))) with e|e <;>
    rw [e] <;> simp

private theorem low_coeff (n m k : ℕ) (lo : k≤m+2) (j : Fin (n+3)) :
    (R (letter k (m+2-k))).coeff (m+j.rev.val+1) = lowRow n (k+1) j := by
  rw [lowRow,Fin.val_rev]
  split
  · rw [show m+(n+3-(j.val+1))+1=k+(m+2-k)-0+1 by omega,letter_coeff _ _ _ (by omega)]
    simp
  split
  · rw [show m+(n+3-(j.val+1))+1=k+(m+2-k)-1+1 by omega,letter_coeff _ _ _ (by omega)]
  split
  · rw [show m+(n+3-(j.val+1))+1=k+(m+2-k)-2+1 by omega,letter_coeff _ _ _ (by omega)]
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt (R_degree _)
  rw [letter_weight]
  omega

theorem low_node {W : Fin (n+3) → ℕ} (d : (Tiles.diagonal m W).det^2=1)
    (top : ∀ i, wt (W i)<m+(n+3))
    (i : Fin (n+3)) (w : wt (W i)=m+2) (sm : W i<2^(wt (W i)+1)) :
    ∃ u, AllowedNode u ∧ W i=nodeWord (m+2) u ∧ backwards m W i=lowRow n u := by
  obtain ⟨k,lo,e⟩ := small_letter sm
  rw [w] at lo e
  refine ⟨k+1,?_,e,?_⟩
  · by_cases z : k=0
    · exact Or.inl (by omega)
    have a : First k (W i) := e.symm ▸ letter_first (by omega) _
    have v := first_divisor W top d i a (r:=3) (by omega)
    rw [show modulus 3=6 by decide +kernel] at v
    have g := Nat.le_of_dvd (by decide) v
    unfold AllowedNode
    have ne4 : k+1≠4 := fun h => (show ¬4∣6 by decide) (h ▸ v)
    have ne5 : k+1≠5 := fun h => (show ¬5∣6 by decide) (h ▸ v)
    omega
  funext j
  simp only [backwards,ordinary,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Fin.revPerm_apply,e]
  exact low_coeff n m k lo j

theorem high_node {W : Fin (n+1) → ℕ} (i : Fin (n+1))
    (w : wt (W i)=m+n) (sm : W i<2^(wt (W i)+1)) :
    ∃ k, W i=nodeWord (m+n) (k+1) ∧
      ∀ j, backwards m W i j = ((k+1).choose (j.val+1):ℤ) := by
  obtain ⟨k,lo,e⟩ := small_letter sm
  rw [w] at lo e
  refine ⟨k,e,fun j => ?_⟩
  simp only [backwards,ordinary,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Fin.revPerm_apply,e]
  rw [Fin.val_rev,show m+(n+1-(j.val+1))+1=k+(m+n-k)-j.val+1 by omega,
    letter_coeff _ _ _ (by omega)]

def highSet (n h a b : ℕ) : Finset ℕ :=
  (((Icc 1 (n+2)).erase a).erase b).image (nodeWord h)

theorem Missing.high {k : Fin n → ℕ} {a b : ℕ} (g : Missing k a b)
    (h : ℕ) : codes (fun i => nodeWord h (k i+1))=highSet n h a b := by
  have u : (univ.image (fun i => k i+1))=(((Icc 1 (n+2)).erase a).erase b) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact mem_erase.mpr ⟨(g.away i).2,mem_erase.mpr
        ⟨(g.away i).1,mem_Icc.mpr ⟨Nat.succ_pos _,g.cap i⟩⟩⟩
    have p := g.apos
    have q := g.lt
    have r := g.bound
    have am : a ∈ Icc 1 (n+2) := mem_Icc.mpr ⟨p,by omega⟩
    have bm : b ∈ (Icc 1 (n+2)).erase a :=
      mem_erase.mpr ⟨q.ne',mem_Icc.mpr ⟨by omega,r⟩⟩
    rw [card_erase_of_mem bm,card_erase_of_mem am,Nat.card_Icc,
      card_image_of_injective _ (by intro i j e;exact g.inj (Nat.add_right_cancel e)),
      card_univ,Fintype.card_fin]
    omega
  rw [highSet,← u,image_image]
  rfl

theorem codes_front (W : Fin (n+1) → ℕ) :
    codes W=insert (W 0) (codes (fun i => W i.succ)) := by
  ext x
  simp only [codes,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ]
  simp [eq_comm]

end WordBases.Pieces.WindowPoly
