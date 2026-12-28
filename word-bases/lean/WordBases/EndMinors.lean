module
public import WordBases.ScaledMinor

/-! Heavy-row subdeterminants common to the two weight-two profiles. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset Matrix
variable {n : ℕ}

def sampled (k w : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => nextColumn k (w j) i

private theorem sampled_last (k w : Fin (n+1) → ℕ)
    (h : ∀ i, (i : Fin (n+1)).val<n → w i=i.val) :
    sampled k w = (pascalWindow k).updateCol (Fin.last n) (nextColumn k (w (Fin.last n))) := by
  ext i j
  by_cases e : j=Fin.last n
  · rw [e,Matrix.updateCol_self]
    rfl
  have g : j.val≠n := fun t => e (Fin.ext t)
  rw [Matrix.updateCol_ne e]
  simp only [sampled,Matrix.of_apply,h j (by omega),nextColumn,pascalWindow]

private theorem shift_one (k : Fin (n+1) → ℕ) :
    (pascalWindow k).det ∣ ((n:ℤ)+2) * (skipped k).det :=
  ⟨excess k,by rw [← skip_minor,mul_comm]⟩

private theorem same_last (k : Fin (n+1) → ℕ) :
    (pascalWindow k).updateCol (Fin.last n) (nextColumn k n) = pascalWindow k := by
  ext i j
  by_cases e : j=Fin.last n
  · rw [e,Matrix.updateCol_self]
    rfl
  rw [Matrix.updateCol_ne e]

theorem end_single (k w : Fin (n+1) → ℕ)
    (h : ∀ i, (i : Fin (n+1)).val<n → w i=i.val)
    (b : n≤w (Fin.last n) ∧ w (Fin.last n)≤n+2) :
    (pascalWindow k).det ∣ ((n:ℤ)+2)*((n:ℤ)+3) * (sampled k w).det := by
  rw [sampled_last _ _ h]
  rcases (show w (Fin.last n)=n ∨ w (Fin.last n)=n+1 ∨ w (Fin.last n)=n+2 by omega)
    with r|r|r
  · rw [r,same_last]
    exact dvd_mul_left _ _
  · rw [r,mul_comm ((n:ℤ)+2),mul_assoc]
    exact dvd_mul_of_dvd_right (shift_one k) _
  · rw [r]
    exact scaled_two k (Fin.last n)

private theorem swap_final (k w : Fin (n+2) → ℕ)
    (h : ∀ i, (i : Fin (n+2)).val<n → w i=i.val)
    (a : w (Fin.last n).castSucc=n+1)
    (b : w (Fin.last (n+1))=n+2) :
    sampled k w =
      ((pascalWindow k).updateCol (Fin.last n).castSucc (nextColumn k (n+2))).submatrix
        id (Equiv.swap (Fin.last n).castSucc (Fin.last (n+1))) := by
  ext i j
  rw [Matrix.submatrix_apply,id_eq]
  by_cases u : j=(Fin.last n).castSucc
  · rw [u,Equiv.swap_apply_left,Matrix.updateCol_ne (by simp [Fin.ext_iff])]
    simp [sampled,a,nextColumn,pascalWindow]
  by_cases v : j=Fin.last (n+1)
  · rw [v,Equiv.swap_apply_right,Matrix.updateCol_self]
    simp [sampled,b]
  have g : j.val<n := by
    have e : j.val≠n := fun t => u (Fin.ext t)
    have f : j.val≠n+1 := fun t => v (Fin.ext t)
    omega
  rw [Equiv.swap_apply_of_ne_of_ne u v,Matrix.updateCol_ne u]
  simp only [sampled,Matrix.of_apply,h j g,nextColumn,pascalWindow]

theorem end_pair (k w : Fin (n+2) → ℕ)
    (h : ∀ i, (i : Fin (n+2)).val<n → w i=i.val)
    (a : w (Fin.last n).castSucc=n ∨ w (Fin.last n).castSucc=n+1)
    (b : w (Fin.last (n+1))=n+1 ∨ w (Fin.last (n+1))=n+2)
    (mono : w (Fin.last n).castSucc < w (Fin.last (n+1))) :
    (pascalWindow k).det ∣ ((n:ℤ)+2)*((n:ℤ)+3) * (sampled k w).det := by
  rcases a with g|g
  · have l (i : Fin (n+2)) (lt : i.val<n+1) : w i=i.val := by
      by_cases low : i.val<n
      · exact h i low
      have eq : i=(Fin.last n).castSucc := Fin.ext (show i.val=n by omega)
      rw [eq,g];rfl
    rw [sampled_last _ _ l]
    rcases b with b|b
    · rw [b,same_last]
      exact dvd_mul_left _ _
    rw [b,mul_assoc]
    apply dvd_mul_of_dvd_right
    have q := shift_one k
    rw [show (↑(n+1):ℤ)+2=(n:ℤ)+3 by push_cast;ring] at q
    exact q
  have eq : w (Fin.last (n+1))=n+2 := by omega
  rw [swap_final _ _ h g eq,Matrix.det_permute',mul_left_comm]
  exact dvd_mul_of_dvd_right (scaled_two k (Fin.last n).castSucc) _

end WordBases.Pieces.WindowPoly
