module
public import WordBases.Cap

/-! Inserting zeros after the first one is affine in 2^t. -/
@[expose] public section
namespace WordBases
open SequenceProofs RisingRows

variable {m r s : ℕ}

def stretch (s r t : ℕ) := 2^s * 2^t + r

theorem stretch_weight (hr : r < 2^s) (t : ℕ) :
    wt (stretch s r t) = wt r + 1 := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simpa [stretch,this] using (single_row t).1
  | succ s ih =>
    rw [pow_succ] at hr
    have e := ih (r:=r/2) (by omega)
    unfold stretch at *
    rw [pow_succ',mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · rw [show 2*(2^s*2^t)+r = 2*(2^s*2^t+r/2) by omega,wt_even,e,
        show r = 2*(r/2) from by omega,wt_even]
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    · rw [show 2*(2^s*2^t)+r = 2*(2^s*2^t+r/2)+1 by omega,wt_odd,e]
      have q : wt r = wt (r/2)+1 := by
        convert wt_odd (r/2) using 2; omega
      rw [q]

theorem stretch_row (hr : r < 2^s) (t i : ℕ) :
    (B (stretch s r t) i : ℤ) =
      (2:ℤ)^t * B (2^s+r) i + (1-(2:ℤ)^t) * B r i := by
  induction s generalizing r i with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst r
    simp only [stretch,pow_zero,one_mul,Nat.add_zero]
    have e : i=0 ∨ i=1 ∨ i=2 ∨ 2 < i := by omega
    rcases e with rfl|rfl|rfl|h
    · simp
    · simp
    · rw [B_two,B_two,B_two]
      push_cast; ring
    · rw [B_above (by rw [(single_row t).1]; omega),B_above (n:=1) (by
        have : wt 1 = 1 := by decide +kernel
        omega),B_above (n:=0) (by rw [wt_zero]; omega)]
      simp
  | succ s ih =>
    rw [pow_succ] at hr
    have e := ih (r:=r/2) (by omega)
    unfold stretch at *
    rw [pow_succ',mul_assoc]
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · have f : B r i = i*B (r/2) i := by
        convert B_even (r/2) i using 2; omega
      rw [show 2*(2^s*2^t)+r = 2*(2^s*2^t+r/2) by omega,
        show 2*2^s+r = 2*(2^s+r/2) by omega,f,B_even,B_even]
      push_cast; rw [e]; ring
    · have f : B r i = i*B (r/2) i + B (r/2) (i-1) := by
        convert B_odd (r/2) i using 2; omega
      rw [show 2*(2^s*2^t)+r = 2*(2^s*2^t+r/2)+1 by omega,
        show 2*2^s+r = 2*(2^s+r/2)+1 by omega,f,B_odd,B_odd]
      push_cast; rw [e,e]; ring

def front (W : Fin m → ℕ) (n : ℕ) : Fin (m+1) → ℕ := Fin.cons (α := fun _ => ℕ) n W

def volumeAt (W : Fin m → ℕ) (n : ℕ) := (blockMatrix (front W n)).det

theorem stretch_det (hr : r < 2^s) (W : Fin m → ℕ) (t : ℕ) :
    volumeAt W (stretch s r t) =
      (2:ℤ)^t * volumeAt W (2^s+r) + (1-(2:ℤ)^t)*volumeAt W r := by
  let M := blockMatrix (front W r)
  let v (a : ℕ) := fun i : Fin (m+1) => (B a (i.val+1) : ℤ)
  have e (a : ℕ) : volumeAt W a = (M.updateRow 0 (v a)).det := by
    unfold volumeAt
    congr 1
    ext i j
    cases i using Fin.cases with
    | zero => simp [blockMatrix,front,v]
    | succ i => simp [M,blockMatrix,front]
  have d : v (stretch s r t) = (2:ℤ)^t • v (2^s+r) + (1-(2:ℤ)^t) • v r := by
    ext i
    simpa [v] using stretch_row hr t (i.val+1)
  rw [e,e,e,d,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul]

theorem stretch_unit (hr : r < 2^s) (W : Fin m → ℕ)
    (h : Sharp.IsUnitFamily (front W (stretch s r 0))) (e : volumeAt W (2^s+r) = volumeAt W r)
    (t : ℕ) : Sharp.IsUnitFamily (front W (stretch s r t)) := by
  rw [unit_iff_blocks] at h ⊢
  refine ⟨?_,?_⟩
  · intro i
    have a := h.1 i
    cases i using Fin.cases <;> simp only [front,Fin.cons_zero,Fin.cons_succ,stretch_weight hr] at a ⊢
    all_goals exact a
  · have a : (volumeAt W (stretch s r 0))^2 = 1 := h.2
    change (volumeAt W (stretch s r t))^2 = 1
    rw [stretch_det hr,e,show ∀ p z : ℤ, p*z+(1-p)*z = z by intros;ring]
    simpa [stretch,e] using a

/-- Two unit specializations far enough apart certify the entire first-gap family.
The two determinants may initially be specified only up to sign. -/
theorem stretch_rigidity (hr : r < 2^s) (W : Fin m → ℕ) {u v : ℕ}
    (sep : 2^u+3 ≤ 2^v)
    (hu : Sharp.IsUnitFamily (front W (stretch s r u)))
    (hv : Sharp.IsUnitFamily (front W (stretch s r v))) :
    ∀ t, Sharp.IsUnitFamily (front W (stretch s r t)) := by
  rw [unit_iff_blocks] at hu hv
  let a := volumeAt W (2^s+r)
  let b := volumeAt W r
  let f (t : ℕ) := volumeAt W (stretch s r t)
  have hunit (x : ℤ) (h : x^2 = 1) : x = 1 ∨ x = -1 := by
    rwa [sq, Int.mul_eq_one_iff_eq_one_or_neg_one, and_self,and_self] at h
  have U := hunit (f u) hu.2
  have V := hunit (f v) hv.2
  have diff : ((2:ℤ)^v - 2^u)*(a-b) = f v - f u := by
    unfold f a b
    rw [stretch_det hr,stretch_det hr]
    ring
  have big : (3:ℤ) ≤ (2:ℤ)^v-2^u := by
    have : (2:ℤ)^u+3 ≤ 2^v := by exact_mod_cast sep
    omega
  have eq : a = b := by
    rcases lt_trichotomy a b with lt|eq|gt
    · have h := mul_le_mul_of_nonneg_left (show a-b ≤ -1 by omega)
        (show 0 ≤ (2:ℤ)^v-2^u by omega)
      rw [diff,mul_neg_one] at h; omega
    · exact eq
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ a-b by omega)
        (show 0 ≤ (2:ℤ)^v-2^u by omega)
      rw [diff,mul_one] at h; omega
  have all (t : ℕ) : f t = b := by
    change volumeAt W (stretch s r t) = volumeAt W r
    rw [stretch_det hr,show volumeAt W (2^s+r) = volumeAt W r from eq]
    ring
  intro t
  rw [unit_iff_blocks]
  constructor
  · intro i
    have a0 := hu.1 i
    cases i using Fin.cases <;> simp only [front,Fin.cons_zero,Fin.cons_succ,stretch_weight hr] at a0 ⊢
    all_goals exact a0
  · change (f t)^2 = 1
    rw [all t,← all u]
    exact hu.2

end WordBases
