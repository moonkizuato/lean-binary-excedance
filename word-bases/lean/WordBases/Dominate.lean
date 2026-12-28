module
public import WordBases.Levels

/-! Exact domination for separated nonnegative integer exponents. -/
@[expose] public section
namespace WordBases
namespace Large

def score : List ℕ → List ℕ → ℕ
  | b::bs, x::xs => b^x * score bs xs
  | _, _ => 1

def fits : List ℕ → List ℕ → Bool
  | [], [] => true
  | b::bs, a::as' => 0 < b && b ≤ a && a ≤ 6 && fits bs as'
  | _, _ => false

def tall (xs : List ℕ) : Prop := ∀ x ∈ xs, 32 ≤ x

private theorem scalar (a b x : ℕ) (hb : b < a) (ha : a ≤ 6) (hx : 32 ≤ x) :
    256 * b^x ≤ a^x := by
  have small : ∀ u v : Fin 7, v.val < u.val → 256 * v.val^32 ≤ u.val^32 := by
    decide +kernel
  have h := small ⟨a,by omega⟩ ⟨b,by omega⟩ hb
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left hb.le k)

theorem bound {bs as' xs : List ℕ} (h : fits bs as' = true)
    (t : tall xs) (len : xs.length = as'.length) :
    0 < score as' xs ∧ score bs xs ≤ score as' xs ∧
      (bs ≠ as' → 256 * score bs xs ≤ score as' xs) := by
  induction as' generalizing bs xs with
  | nil =>
    cases bs <;> cases xs <;> simp_all [score,fits]
  | cons a rest ih =>
    cases bs with
    | nil => simp [fits] at h
    | cons b tail =>
      cases xs with
      | nil => simp at len
      | cons x xs =>
        simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨⟨⟨hb,le⟩,ha⟩,rec⟩ := h
        have hx := t x (by simp)
        have ts : tall xs := fun i hi => t i (by simp [hi])
        obtain ⟨hp,hh,hs⟩ := ih rec ts (by simpa using len)
        have hpow := Nat.pow_le_pow_left le x
        simp only [score]
        refine ⟨Nat.mul_pos (pow_pos (hb.trans_le le) x) hp,Nat.mul_le_mul hpow hh,?_⟩
        intro ne
        by_cases eq : b=a
        · rw [mul_left_comm]
          exact Nat.mul_le_mul hpow (hs (fun he => ne (by rw [eq,he])))
        · rw [← mul_assoc]
          exact Nat.mul_le_mul (scalar a b x (by omega) ha hx) hh

abbrev Term := ℤ × List ℕ

def value (xs : List ℕ) : List Term → ℤ
  | [] => 0
  | (z,b)::l => z * (score b xs : ℤ) + value xs l

def mass : List Term → ℕ
  | [] => 0
  | (z,_)::l => z.natAbs + mass l

def below (a : List ℕ) : List Term → Bool
  | [] => true
  | (_,b)::l => fits b a && b != a && below a l

private theorem estimate {xs a : List ℕ} {l : List Term}
    (t : tall xs) (len : xs.length = a.length) (h : below a l = true) :
    256 * |value xs l| ≤ (mass l : ℤ) * score a xs := by
  induction l with
  | nil => simp [value,mass]
  | cons g l ih =>
    obtain ⟨z,b⟩ := g
    simp only [below,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨hf,hn⟩,hl⟩ := h
    have bd : (256 : ℤ) * score b xs ≤ score a xs := by
      exact_mod_cast (bound hf t len).2.2 hn
    rw [value,mass,Nat.cast_add,add_mul]
    calc
      _ ≤ 256*(|z*(score b xs : ℤ)| + |value xs l|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by decide)
      _ ≤ _ := by
        rw [mul_add,abs_mul, abs_of_nonneg (Nat.cast_nonneg (score b xs) : (0:ℤ) ≤ _),mul_left_comm,Int.natCast_natAbs]
        exact add_le_add (mul_le_mul_of_nonneg_left bd (abs_nonneg z)) (ih hl)

theorem nonzero (xs a : List ℕ) (z : ℤ) (l : List Term)
    (t : tall xs) (len : xs.length = a.length)
    (h : fits a a = true ∧ below a l = true ∧ mass l < 256 ∧ z ≠ 0) :
    value xs ((z,a)::l) ≠ 0 := by
  obtain ⟨ha,hl,hm,hz⟩ := h
  have pos : (0:ℤ) < score a xs := by exact_mod_cast (bound ha t len).1
  have small := estimate t len hl
  have strict : (mass l:ℤ) * score a xs < 256 * (score a xs : ℤ) :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hm) pos
  intro e
  rw [value,add_eq_zero_iff_eq_neg] at e
  have abs := congrArg (fun u : ℤ => |u|) e
  simp only [abs_mul, abs_neg,abs_of_pos pos] at abs
  have large := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ |z| by have := abs_pos.mpr hz; omega) pos.le
  rw [one_mul,abs] at large
  omega

end Large
end WordBases
