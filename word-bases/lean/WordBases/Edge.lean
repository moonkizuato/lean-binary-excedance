module

public import WordBases.Order

/-! Exceptional orientation with middle word 11. -/
@[expose] public section
namespace WordBases

def offset (p : Pt) : ℤ := 2*(p.2:ℤ)+1-p.1

theorem edge_area (a : ℕ) (p : Pt) :
    area (pt a 0) (pt 1 0) p = ((powCode a:ℤ)-1)*offset p := by
  rw [area_poly, offset]
  simp only [pt, pow_zero, mul_one, show powCode 1 = 1 by rfl]
  push_cast
  ring

private theorem power_gap (b : ℕ) :
    2*(3:ℤ)^(b+1) ≥ 3*2^(b+1) ∧ (2*(3:ℤ)^(b+1) = 3*2^(b+1) → b=0) := by
  induction b with
  | zero => exact ⟨by decide, fun _ => rfl⟩
  | succ b ih =>
    have h := ih.1
    have hp : (0:ℤ) < 2^(b+1) := pow_pos (by decide) _
    rw [pow_succ (3:ℤ) (b+1),pow_succ (2:ℤ) (b+1)]
    omega

private theorem offset_eq (v b : ℕ) (h : offset (pt v (b+1)) = 1 ∨
    offset (pt v (b+1)) = -1) : (pt v (b+1)).1 = 2 ∨ (pt v (b+1)).1 = 6 := by
  have e : offset (pt v (b+1)) =
      2*(powCode v:ℤ)*(3^(b+1)-2^(b+1))+1-2^(b+1) := by
    unfold offset pt
    dsimp
    ring
  rw [e] at h
  have h2 : (0:ℤ) < 2^(b+1) := pow_pos (by decide) _
  by_cases hv : powCode v = 0
  · rw [hv] at h
    have ht : (2:ℤ)^(b+1)=2 := by simp only [Nat.cast_zero,mul_zero,zero_mul] at h; omega
    have ht' : (2:ℕ)^(b+1)=2 := by exact_mod_cast ht
    exact Or.inl (by simp [pt,hv,ht'])
  obtain ⟨hg,heq⟩ := power_gap b
  have hy : (0:ℤ) < 3^(b+1)-2^(b+1) := by omega
  have hv' : 0 ≤ (powCode v:ℤ)-1 := by omega
  have hp := mul_nonneg hv' hy.le
  have extra : (powCode v:ℤ)*(3^(b+1)-2^(b+1)) ≥ (3^(b+1)-2^(b+1)) := by
    rw [sub_mul,one_mul] at hp
    exact sub_nonneg.mp hp
  rw [mul_assoc] at h
  have hb : b=0 := heq (by omega)
  subst b
  norm_num at h
  have hv1 : powCode v = 1 := by omega
  exact Or.inr (by simp [pt,hv1])

theorem edge_codes (a : ℕ) {p : Pt} (hp : Valid p) (he : p.1%2 = 0)
    (h : UnitArea (pt a 0) (pt 1 0) p) :
    ((pt a 0).1 = 1 ∨ (pt a 0).1 = 5) ∧ (p.1 = 0 ∨ p.1 = 2 ∨ p.1 = 6) := by
  have e : (((powCode a:ℤ)-1)*offset p)^2 = 1 := by
    rw [← edge_area]
    rcases h with h|h <;> rw [h] <;> decide
  rw [mul_pow] at e
  have h' := Int.mul_eq_one_iff_eq_one_or_neg_one.mp e
  have hp1 : ((powCode a:ℤ)-1)^2 = 1 := by
    have := sq_nonneg ((powCode a:ℤ)-1)
    omega
  have hp2 : (offset p)^2 = 1 := by
    rw [hp1,one_mul] at e; exact e
  rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at hp1 hp2
  constructor
  · simp only [pt,pow_zero,mul_one]
    omega
  · rcases even_third hp he with rfl|⟨v,b,rfl⟩
    · exact Or.inl rfl
    exact Or.inr (offset_eq v b (by tauto))

theorem not_origin (a b : ℕ) (h : UnitArea (pt a 0) (pt 1 (b+1)) (0,0)) :
    False := by
  have e : area (pt a 0) (pt 1 (b+1)) (0,0) =
      3*((2:ℤ)^(b+1)*powCode a-(2*powCode a+1)*(3:ℤ)^b) := by
    rw [area_poly]
    simp only [pt,pow_zero,mul_one,show powCode 1 = 1 by rfl]
    push_cast
    rw [pow_succ (3:ℤ)]
    ring
  unfold UnitArea at h
  omega

end WordBases
