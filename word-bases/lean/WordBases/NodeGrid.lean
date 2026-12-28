module
public import WordBases.UniformDelay

/-! The support and height constraints on every row of the one-zero
matrix in ordinary coordinates, for any number of rows and offset. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs RisingRows RowPoly Polynomial Finset
variable {n m : ℕ} {W : Fin n → ℕ}

abbrev Node := ℕ × ℕ

def readNode (m : ℕ) (a : Node) := nodeWord (m+a.1) a.2

def nodeRow (a : Node) (j : Fin n) : ℤ :=
  if j.val ≤ a.1 then (a.2.choose (a.1+1-j.val):ℤ) else 0

theorem node_row (m h k : ℕ) (lo : k≤m+h) (j : Fin n) :
    (R (letter k (m+h-k))).coeff (m+j.val+1) = nodeRow (h,k+1) j := by
  simp only [nodeRow]
  split
  · rw [show m+j.val+1=k+(m+h-k)-(h-j.val)+1 by omega,
      letter_coeff _ _ _ (by omega),show h-j.val+1=h+1-j.val by omega]
  exact coeff_eq_zero_of_natDegree_lt ((R_degree _).trans_lt (by rw [letter_weight];omega))

theorem node_data (unit : (Tiles.diagonal m W).det^2=1) (top : ∀ i, wt (W i)<m+n)
    (small : ∀ x ∈ codes W, x < 2^(wt x+1))
    (i : Fin n) (h : ℕ) (w : wt (W i)=m+h) :
    ∃ t, 0<t ∧ t ∣ modulus (h+1) ∧ W i=readNode m (h,t) ∧
      ordinary m W i=nodeRow (h,t) := by
  obtain ⟨k,lo,e⟩ := small_letter (small _ (mem_image_of_mem W (mem_univ i)))
  rw [w] at lo e
  refine ⟨k+1,Nat.succ_pos _,?_,e,?_⟩
  · by_cases z : k=0
    · simp [z]
    exact first_divisor W top unit i (e.symm ▸ letter_first (by omega) _) (by omega)
  funext j
  simp only [ordinary,Matrix.of_apply,e]
  exact node_row m h k lo j

theorem volume_bounds_node {s : ℕ} {k : Fin s → ℕ} (inj : Function.Injective k)
    (i : Fin s) : (k i+1).choose s ≤ volume k := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ t =>
    let σ := Tuple.sort k
    have mono : StrictMono (k ∘ σ) :=
      (Tuple.monotone_sort k).strictMono_of_injective (inj.comp σ.injective)
    obtain ⟨j,rfl⟩ := σ.surjective i
    have b := volume_span mono
    rw [volume_perm] at b
    have g : k (σ j) ≤ (k ∘ σ) (Fin.last t) := mono.monotone (Fin.le_last j)
    exact (Nat.choose_le_choose _ (Nat.succ_le_succ g)).trans b

end WordBases.Pieces.WindowPoly
