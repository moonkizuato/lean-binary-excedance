module
public import WordBases.TailLengths

/-! At cap n+7 the last six entries are a fixed linear transformation
of the preceding three whenever the local catalogue is saturated. -/
@[expose] public section
namespace WordBases.Pieces
variable {n i : ℕ}

noncomputable def slice (i n : ℕ) := (visible (n+i) (n+7)).ncard

def boundary (i x y z : ℕ) :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => 14*x+y+z
  | 4 => 14*x+15*y+2*z
  | 5 => 28*x+16*y+16*z
  | 6 => 196*x+42*y+29*z
  | _ => 308*x+148*y+57*z

theorem boundary_step (size : 2≤n) (tight : choices (n+4) (n+12)≤15)
    (k d : ℕ) (e : k+d=4) :
    slice (k+3) n = slice (k+2) n + slice (k+1) n + slice k n * levels d := by
  have lo : 2≤n+k := by omega
  have c : choices (n+k) (n+k+8)≤15 := by
    have h := choices_persist (n+k) (n+k+8) d (M:=n+12) (by omega)
    rw [show n+k+d=n+4 by omega] at h
    exact h.trans tight
  have t := measured lo c (d:=d) (by omega)
  rw [show n+k+3+d=n+7 by omega] at t
  unfold slice
  rw [← add_assoc n k 3,← add_assoc n k 2,← add_assoc n k 1,
    visible_rec lo (by omega),t]

theorem boundary_exact (size : 2≤n) (tight : choices (n+4) (n+12)≤15) (hi : i≤8) :
    slice i n = boundary i (slice 0 n) (slice 1 n) (slice 2 n) := by
  have t := boundary_step size tight
  have a := t 0 4 rfl
  have b := t 1 3 rfl
  have c := t 2 2 rfl
  have d := t 3 1 rfl
  have e := t 4 0 rfl
  have g : slice 8 n=slice 7 n := shortest (n+3)
  norm_num [levels] at a b c d e
  interval_cases i <;> simp only [boundary] <;> omega

theorem lower_caps {j L M : ℕ} (tight : choices j L≤15) (r : ℕ)
    (room : M+r≤L) {k : ℕ} (e : k+r=j) : choices k M≤15 := by
  subst j
  exact (choices_persist k M r room).trans tight

theorem boundary_model (size : 2≤n) (tight : choices (n+4) (2*n+10)≤15) (hi : i≤8) :
    let A := (visible 4 (n+7)).ncard
    slice i n = boundary i (modelCount A n) (modelCount A (n+1)) (modelCount A (n+2)) := by
  have e (r : ℕ) (hr : r≤2) : slice r n=modelCount (visible 4 (n+7)).ncard (n+r) := by
    have p (j : ℕ) (hj : 2≤j) (top : j+3≤n+r) : choices j (n+7)≤15 := by
      exact lower_caps tight (n+4-j) (by omega) (by omega)
    exact model_exact (by omega) (by omega) rfl p
  dsimp only
  have t := (choices_mono (n+4) (L:=n+12) (M:=2*n+10) (by omega)).trans tight
  rw [boundary_exact size t hi, e 0 (by decide),e 1 (by decide),e 2 le_rfl,add_zero]

end WordBases.Pieces
