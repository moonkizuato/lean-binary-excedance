module
public import WordBases.SecondMatch

/-! The three allowable completions in each of the two families. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Matrix Finset
variable {n u v : ℕ}

private theorem from_volume (k : Fin (n+1) → ℕ) (big : 4≤n+1)
    (p : 0<volume k) (sm : volume k≤(n+3)*(n+2)) :
    ∃ a b, Missing k a b ∧ Ends (n+3) a b := by
  have inj : Function.Injective k := by
    intro i j e
    by_contra ne
    have g : pascalWindow k i=pascalWindow k j := by funext l;simp [pascalWindow,e]
    rw [volume,Matrix.det_zero_of_row_eq ne g] at p
    simp at p
  let σ := Tuple.sort k
  have h : StrictMono (k ∘ σ) :=
    (Tuple.monotone_sort k).strictMono_of_injective (inj.comp σ.injective)
  have cap (i : Fin (n+1)) : k i+1≤n+1+2 := by
    have top : volume (k ∘ σ)≤(n+1+1)*(n+1+2) := by
      rw [volume_perm,mul_comm]
      exact sm
    have t := small_volume_labels h big top (σ.symm i)
    rw [Function.comp_apply,Equiv.apply_symm_apply] at t
    omega
  obtain ⟨a,b,g⟩ := missing_pair inj cap
  exact ⟨a,b,g,volume_ends g big sm⟩

theorem abs_unit {z : ℤ} (e : z^2=1) : z.natAbs=1 := by
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at e
  rcases e with h|h <;> rw [h.1] <;> decide

private theorem row_support (n w : ℕ) (j : Fin (n+3)) (lo : j.val<n) :
    lowRow n w j=0 := by
  rw [lowRow]
  split_ifs <;> omega

theorem mono_complete (k : Fin (n+5) → ℕ) (A : Matrix (Fin (n+6)) (Fin (n+6)) ℤ)
    (unit : A.det^2=1) (hu : AllowedNode u) (row : A 0=lowRow (n+3) u)
    (rest : ∀ i j, A i.succ j=nextColumn k j.val i) :
    ∃ a b, Missing k a b ∧ FirstMatch n u a b := by
  have top (j : Fin (n+6)) (lo : j.val<n+3) : A 0 j=0 := by rw [row,row_support _ _ _ lo]
  have d := unit_volume_dvd (r:=n+3) k unit (first_dvd k A top rest)
  have p := Nat.pos_of_dvd_of_pos d (by positivity)
  have s := Nat.le_of_dvd (by positivity) d
  have sm : volume k≤(n+7)*(n+6) := by
    rw [mul_comm] at s
    exact s.trans (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨a,b,h,e⟩ := from_volume k (by omega) p sm
  have f := abs_unit unit
  rw [score_first h A row rest] at f
  exact ⟨a,b,h,first_match h.apos h.lt e hu f⟩

theorem double_complete (k : Fin (n+4) → ℕ) (A : Matrix (Fin (n+6)) (Fin (n+6)) ℤ)
    (unit : A.det^2=1) (hu : AllowedNode u) (hv : AllowedNode v)
    (p : A 0=lowRow (n+3) u) (q : A (Fin.succ 0)=lowRow (n+3) v)
    (rest : ∀ (i : Fin (n+4)) j, A i.succ.succ j=nextColumn k j.val i) :
    ∃ a b, Missing k a b ∧ (SecondMatch n u v a b ∨ SecondMatch n v u a b) := by
  have top (i j : Fin (n+6)) (lo : i.val<2) (hi : j.val<n+3) : A i j=0 := by
    rcases (show i=0 ∨ i=Fin.succ 0 by
      simp only [Fin.ext_iff,Fin.val_zero,Fin.val_succ];omega) with rfl|rfl
    · rw [p,row_support _ _ _ hi]
    rw [q,row_support _ _ _ hi]
  have d := unit_volume_dvd (r:=n+3) k unit (second_dvd k A top rest)
  have pos := Nat.pos_of_dvd_of_pos d (by positivity)
  have sm := Nat.le_of_dvd (by positivity) d
  rw [mul_comm] at sm
  obtain ⟨a,b,h,e⟩ := from_volume k (by omega) pos sm
  have f := abs_unit unit
  rw [score_second h A p q rest] at f
  refine ⟨a,b,h,?_⟩
  rcases lt_trichotomy u v with lt|rfl|gt
  · exact Or.inl (second_match h.apos h.lt e hu hv lt f)
  · simp [doubleScore,mul_comm] at f
  have g : doubleScore (n+3) v u a b= -doubleScore (n+3) u v a b := by
    unfold doubleScore
    ring
  exact Or.inr (second_match h.apos h.lt e hv hu gt (by rw [g,Int.natAbs_neg,f]))

end WordBases.Pieces.WindowPoly
