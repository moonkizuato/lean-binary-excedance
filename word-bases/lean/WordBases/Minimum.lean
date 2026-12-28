module
public import WordBases.LeadingTerm

/-! The shortest possible cap forces a single pure last word. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset
variable {m L n : ℕ}

theorem weight_ceiling {x : ℕ} (h : x<2^L) : wt x≤L ∧ (wt x=L → x+1=2^L) := by
  induction L generalizing x with
  | zero =>
    have : x=0 := by simp at h;omega
    simp [this,wt_zero]
  | succ L ih =>
    rw [pow_succ] at h ⊢
    have ⟨a,b⟩ := ih (x:=x/2) (by omega)
    rcases (show x=2*(x/2) ∨ x=2*(x/2)+1 by omega) with e|e
    · rw [e,wt_even];omega
    · rw [e,wt_odd];omega

theorem repeated_max {c : Fin n → ℕ} {i j : Fin n} (ne : i≠j)
    (hi : c i=L) (hj : c j=L) (m : ℕ) : (bounded m c L).ncard=0 := by
  suffices e : bounded m c L=∅ by rw [e,Set.ncard_empty]
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨⟨X,d,w,rfl⟩,len⟩
  have pure (k : Fin n) (h : c k=L) : X k+1=2^L :=
    (weight_ceiling (len _ (mem_image_of_mem X (mem_univ k)))).2 ((w k).trans h)
  have eq : X i=X j := Nat.add_right_cancel ((pure _ hi).trans (pure _ hj).symm)
  have zero : (Tiles.diagonal m X).det=0 := by
    apply Matrix.det_zero_of_row_eq ne
    funext t
    simp only [Tiles.diagonal,Matrix.of_apply,eq]
  rw [zero] at d
  contradiction

theorem last_single (m : ℕ) : (bounded m (fun _ : Fin 1 => m) m).ncard=1 := by
  refine le_antisymm ?_ (single_local m le_rfl)
  have t : bounded m (fun _ : Fin 1 => m) m ⊆ bounded m (fun _ : Fin 1 => m) (m+1) :=
    upto_mono _ (Nat.le_succ _)
  exact (Set.ncard_le_ncard t (bounded_finite _ _ _)).trans_eq
    (forced_card m (.inl rfl) le_rfl)

theorem shortest (n : ℕ) :
    (visible (n+5) (n+4)).ncard=(visible (n+4) (n+4)).ncard := by
  have a : (bounded (n+3) (fun _ : Fin 2 => n+3+1) (n+4)).ncard=0 :=
    repeated_max (i:=0) (j:=1) (by decide) rfl rfl _
  have b : (bounded (n+2) (same (n+2)) (n+4)).ncard=0 :=
    repeated_max (i:=0) (j:=1) (by decide) rfl rfl _
  have c : (bounded (n+2) (lower (n+2)) (n+4)).ncard=0 :=
    repeated_max (i:=1) (j:=2) (by decide) rfl rfl _
  rw [all_pieces,last_single,a,choices,b,c]
  simp

end WordBases.Pieces
