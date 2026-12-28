module
public import WordBases.PathMatch

/-! The determinant criterion in the original word coordinates. The number
of heavy rows is k+1. Positive determinants are counted up to sign. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {e : Fin q → ℕ} {t : Fin k → ℕ} {y : Fin (k+1) → ℕ} {a : ℕ}

def profile (q k : ℕ) : Fin (q+(k+1)) → ℕ :=
  Fin.append (fun _ : Fin q => q+k-1) (fun _ : Fin (k+1) => q+k)

def words (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) : Fin (q+(k+1)) → ℕ :=
  Fin.append (nodeWord (q+k-1) ∘ e) (nodeWord (q+k) ∘ y)

def level (q k a : ℕ) : Set (Finset ℕ) :=
  {S | ∃ W : Fin (q+(k+1)) → ℕ, (Tiles.diagonal 0 W).det.natAbs=a ∧
      (∀ i, wt (W i)=profile q k i) ∧ (∀ i, W i<2^(wt (W i)+1)) ∧ codes W=S}

theorem level_one (q k : ℕ) : level q k 1=single 0 (profile q k) := by
  ext S
  constructor
  · rintro ⟨W,d,w,p,rfl⟩
    have f : (Tiles.diagonal 0 W).det=1 ∨ (Tiles.diagonal 0 W).det= -1 := by omega
    have z : (Tiles.diagonal 0 W).det^2=1 := by rcases f with a|a <;> rw [a] <;> decide
    refine ⟨⟨W,z,by simp [w,raised],rfl⟩,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact p i
  rintro ⟨⟨W,d,w,rfl⟩,sm⟩
  exact ⟨W,abs_unit d,by simpa [raised] using w,fun i =>
    sm _ (mem_image_of_mem W (mem_univ i)),rfl⟩

def Bounded (n : ℕ) (v : Fin k → ℕ) := ∀ i, v i ∈ Icc 1 n

theorem light_range (e : Fin q → ℕ) (ok : Bounded (q+k) e) (i : Fin q) :
    e i ∈ Icc 1 (q+k-1+1) := by
  have h := mem_Icc.mp (ok i)
  exact mem_Icc.mpr ⟨h.1,by omega⟩

theorem word_weights (lo : Bounded (q+k) e) (hi : Bounded (q+k+1) y) (i) :
    wt (words e y i)=profile q k i := by
  cases i using Fin.addCases with
  | left i =>
    rw [words,Fin.append_left,profile,Fin.append_left,Function.comp_apply]
    exact Edge.weight (light_range e lo i)
  | right i =>
    rw [words,Fin.append_right,profile,Fin.append_right,Function.comp_apply]
    exact Edge.weight (hi i)

theorem word_small (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) (i) :
    words e y i<2^(wt (words e y i)+1) := by
  cases i using Fin.addCases
  · rw [words,Fin.append_left];exact letter_small _ _
  rw [words,Fin.append_right];exact letter_small _ _

theorem word_codes (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) :
    codes (words e y) = (univ.image e).image (nodeWord (q+k-1)) ∪
      (univ.image y).image (nodeWord (q+k)) := by
  rw [words,Multiplicity.append_codes,image_image,image_image]
  rfl

theorem path_det (s : Split e t) (hy : StrictMono y) (hi : Bounded (q+k+1) y) :
    (Tiles.diagonal 0 (words e y)).det.natAbs=(gapMatrix y t).det.natAbs := by
  let A := backwards 0 (words e y)
  have top (i) : wt (words e y i)<0+(q+(k+1)) := by
    rw [word_weights s.edge hi]
    cases i using Fin.addCases
    · rw [profile,Fin.append_left];omega
    rw [profile,Fin.append_right];omega
  have same : (Tiles.diagonal 0 (words e y)).det.natAbs=A.det.natAbs := by
    have u := Edge.back_square _ top
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with b|b <;> simp [A,b]
  have z := s.reduce y (A * setup (q+k+1))
    (fun i => light_row (n:=q+k) (W:=@words q k e y) (i.castAdd (k+1)) (s.edge i) (by rw [words,Fin.append_left];rfl))
    (fun i => heavy_row (n:=q+k) (W:=@words q k e y) (Fin.natAdd q i) (hi i) (by rw [words,Fin.append_right];rfl))
  rw [Matrix.det_mul,Int.natAbs_mul,setup_unit,mul_one,compact_det hy
    (fun i => (mem_Icc.mp (s.cut i)).1)] at z
  exact same.trans z

theorem determinant_iff (s : Split e t) (hy : StrictMono y) (hi : Bounded (q+k+1) y)
    (ht : StrictMono t) (p : 0<a) :
    (Tiles.diagonal 0 (words e y)).det.natAbs=a ↔ ∃ r, Fits y t r ∧ lengthAt y r=a := by
  rw [path_det s hy hi]
  exact gap_iff hy ht p

end WordBases.Pieces.WindowPoly.Path
