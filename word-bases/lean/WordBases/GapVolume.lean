module
public import WordBases.Dominate

/-! Signed four-word determinant in the three gap coordinates. -/
@[expose] public section
namespace WordBases
namespace Large
open SequenceProofs RisingRows

def code (g : Triple) : ℕ :=
  2^g.2.2 * (2*(2^g.2.1 * (2*2^g.1+1))+1)

def px (g : Triple) : ℤ :=
  2^g.2.2 * (2*(2^g.2.1 * (2*2^g.1+1))+1)

def py (g : Triple) : ℤ :=
  3^g.2.2 * (3*(3^g.2.1 * 2^g.1) + 2^g.2.1 * (2*2^g.1+1))

def pz (g : Triple) : ℤ :=
  4^g.2.2 * (3^g.2.1 * 2^g.1)

theorem coords (g : Triple) :
    wt (code g) = 3 ∧ (B (code g) 2 : ℤ) = px g ∧ (B (code g) 3 : ℤ) = py g ∧
      (B (code g) 4 : ℤ) = pz g := by
  have e3 : B (2^g.1) 3 = 0 := B_above (by rw [(single_row _).1]; decide)
  have e4 : B (2^g.1) 4 = 0 := B_above (by rw [(single_row _).1]; decide)
  simp only [code,wt_shift,wt_odd,(single_row _).1, B_shift,B_odd,show (4:ℕ)-1=3 by rfl,
    show (3:ℕ)-1=2 by rfl, e3,e4,B_two,px,py,pz]
  push_cast
  constructor
  · trivial
  refine ⟨?_,?_,?_⟩ <;> ring

def det4 (a b c d : Triple) : ℤ :=
  (px b-px a)*((py c-py a)*(pz d-pz a)-(py d-py a)*(pz c-pz a)) -
  (py b-py a)*((px c-px a)*(pz d-pz a)-(px d-px a)*(pz c-pz a)) +
  (pz b-pz a)*((px c-px a)*(py d-py a)-(px d-px a)*(py c-py a))

def words (a b c d : Triple) : Fin 4 → ℕ := ![code a, code b, code c, code d]

theorem geometric (a b c d : Triple) : (blockMatrix (words a b c d)).det = det4 a b c d := by
  rw [volume_eq]
  unfold volume det4
  have h (i : Fin 4) (g : Triple) (hi : words a b c d i = code g) :
      blockMatrix (words a b c d) i 1 = px g ∧ blockMatrix (words a b c d) i 2 = py g ∧
        blockMatrix (words a b c d) i 3 = pz g := by
    simp only [blockMatrix,Matrix.of_apply,hi]
    exact (coords g).2
  obtain ⟨ea,fa,ga⟩ := h 0 a rfl
  obtain ⟨eb,fb,gb⟩ := h 1 b rfl
  obtain ⟨ec,fc,gc⟩ := h 2 c rfl
  obtain ⟨ed,fd,gd⟩ := h 3 d rfl
  simp only [ea,fa,ga,eb,fb,gb,ec,fc,gc,ed,fd,gd]

theorem six_pow (x : ℕ) : (6:ℤ)^x = 2^x * 3^x := by rw [← mul_pow]; rfl
theorem four_pow (x : ℕ) : (4:ℤ)^x = 2^x * 2^x := by rw [← mul_pow]; rfl

end Large
end WordBases
