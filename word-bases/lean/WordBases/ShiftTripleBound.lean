module
public import WordBases.ShiftTripleSort

/-! Pass from the interlacing score to three live terms. With cuts
1, 2 and n, the middle term alone is too large at width at least 16. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Triple
open SequenceProofs Finset Matrix
variable {n m q r s t u v w a b c d : ℕ}


structure Hit (n a u b v c w : ℕ) : Prop where
  chain : 0<a ∧ a<u ∧ u≤b ∧ b<v ∧ v≤c ∧ c<w ∧ w≤n+1
  unit : (piece n a u+piece n b (v-u)+piece n c (w-v)).natAbs=1

theorem Hit.live (h : Hit n a u b v c w) :
    Live n ⟨a,u⟩ ⟨b,v-u⟩ ⟨c,w-v⟩ := by
  obtain ⟨⟨p,l,i,j,k,z,r⟩,d⟩ := h
  have g : Good n ⟨a,u⟩ := by simp only [Good];omega
  have f : Good n ⟨b,v-u⟩ := by simp only [Good];omega
  have big := g.big (by dsimp;omega)
  have high := f.big (by dsimp;omega)
  simp only [term] at big high
  refine ⟨⟨g,f,?_⟩,?_,?_,d,?_⟩
  · dsimp [Good];omega
  · dsimp;omega
  · dsimp;omega
  simp only [term]
  refine ⟨?_,by omega,by omega⟩
  intro eq
  rw [eq,zero_add,piece_abs] at d
  have h1 : w-v=1 := Nat.eq_one_of_dvd_one ⟨_,d.symm⟩
  rw [h1,one_mul,Nat.choose_eq_one_iff] at d
  have ve : v=n := by omega
  subst v
  exact two_live l i j eq

theorem Hit.width_lt (h : Hit n a u b v c w) : n<16 := by
  by_contra! large
  obtain ⟨p,l,i,j,k,z,r⟩ := h.chain
  obtain ⟨x,y,t⟩ := h.live.config large (by dsimp;omega) (by dsimp;omega) (by dsimp;omega)
  dsimp only at x y t
  have a1 : u=2 := by omega
  have first : (piece n a u).natAbs=2*n := by rw [x,a1,piece_abs,Nat.choose_one_right]
  have last : (piece n c (w-v)).natAbs=w-v := by rw [t,piece_abs,Nat.choose_self,mul_one]
  have center : n.choose 2≤(piece n b (v-u)).natAbs := by
    rw [y,piece_abs]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have low : 4*n≤n.choose 2 := by
    have e := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right,show 1+1=(2:ℕ) by rfl] at e
    have f := Nat.mul_le_mul_left n (show 8≤n-1 by omega)
    omega
  have unit := h.unit
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Triple
