module
public import WordBases.ShiftCollide

/-! The complete first-arrival test in node coordinates. At offset one
at least one node must reach the new boundary. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift
open SequenceProofs Finset Matrix
variable {n q k m s w a b : ℕ}

variable {e : Fin q → ℕ} {y t : Fin (k+1) → ℕ}

def Reaches (e : Fin q → ℕ) (y : Fin (k+1) → ℕ) : Prop :=
  (∃ i, e i=q+(k+1)) ∨ (∃ r, y r=q+(k+1)+1)

theorem outside (y : Fin (k+1) → ℕ) (z : ℕ) (h : ∀ i, z ∉ interval y i) (i) : y i≤z := by
  induction i using Fin.induction with
  | zero =>
    have h0 := h 0
    simp [interval,prev] at h0
    exact h0
  | succ i ih =>
    have hn := h i.succ
    simp [interval,prev,ih] at hn
    exact hn

theorem Full.reaches (h : Split e t) (hi : Bounded (q+(k+1)+1) y)
    (f : Full y t) : Reaches e y := by
  by_cases hit : ∃ j, t j=q+(k+1)
  · obtain ⟨j,a⟩ := hit
    have z := (mem_Ico.mp (f j)).2
    have b := mem_Icc.mp (hi j)
    exact Or.inr ⟨j,by omega⟩
  have g : q+(k+1) ∈ missing (q+(k+1)) t := by
    simp [missing,hit];omega
  rw [← h.cover] at g
  obtain ⟨i,_,p⟩ := mem_image.mp g
  exact Or.inl ⟨i,p⟩

theorem find_interval (h : Split e t) (u : (border q y t).det.natAbs=1)
    (a : Reaches e y) (j) : ∃ i, t j ∈ interval y i := by
  by_contra! bad
  have pos (l) : 0<t l := (mem_Icc.mp (h.cut l)).1
  have iso (r : Fin (k+1)) : border q y t r.succ j.succ=0 := by
    rw [indicators _ _ pos,ite_eq_right (bad r)]
  have g := isolated u iso
  rw [top_coeff _ _ pos,coeff_abs,Nat.choose_eq_one_iff] at g
  have e1 : t j=q+(k+1) := by have := pos j;omega
  rcases a with ⟨i,b⟩|⟨i,b⟩
  · exact h.away i j (b.trans e1.symm)
  have := outside _ _ bad i
  omega

private theorem self_index (f : Fin n → Fin n) (h : StrictMono f) (i) : f i=i := by
  let p := Equiv.ofBijective f ⟨h.injective,Finite.surjective_of_injective h.injective⟩
  have g : StrictMono p := h
  have h' : StrictMono p.symm := by
    intro a b hab
    rwa [← g.lt_iff_lt,p.apply_symm_apply,p.apply_symm_apply]
  exact le_antisymm (show p i ≤ i by simpa using h'.id_le (p i)) (h.id_le _)

theorem full_of_unit (h : Split e t) (hy : StrictMono y) (ht : StrictMono t)
    (u : (border q y t).det.natAbs=1) (a : Reaches e y) : Full y t := by
  choose f hf using find_interval h u a
  have mono : StrictMono f := by
    intro i j l
    apply lt_of_le_of_ne (located hy (hf i) (hf j) (ht l).le)
    intro eq
    have hit := hf i
    rw [eq] at hit
    exact l.ne (unique_cut h hy u hit (hf j))
  intro i
  simpa only [self_index f mono i] using hf i

theorem arrival_iff (h : Split e t) (hy : StrictMono y) (ht : StrictMono t)
    (hi : Bounded (q+(k+1)+1) y) :
    ((Tiles.diagonal 1 (liftWords 1 e y)).det.natAbs=1 ∧ Reaches e y) ↔
    Full y t ∧ (score (q+(k+1)) y t).natAbs=1 := by
  constructor
  · rintro ⟨u,a⟩
    have r := u
    rw [window (first k) h hy hi] at u
    have f := full_of_unit h hy ht u a
    exact ⟨f,(f.magnitude h hy hi).symm.trans r⟩
  rintro ⟨f,r⟩
  exact ⟨(f.magnitude h hy hi).trans r,f.reaches h hi⟩

end WordBases.Pieces.WindowPoly.Path.Shift
