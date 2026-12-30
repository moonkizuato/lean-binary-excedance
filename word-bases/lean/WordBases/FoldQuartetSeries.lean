module
public import WordBases.FoldQuartetExpansion

/-! The first two advances have opposite first corrections. In both cases the error after the quadratic term is at most twenty times the cube of the reference weight. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem first_expansion (h : 1429155 ≤ n) :
    Expansion n 1 (threshold n 1) linearOne cubicOne := by
  obtain ⟨s,_,p,_⟩ := first_bracket h
  have a : 2 ≤ n := by omega
  have low : threshold n 1 ≤ 1/32 := by
    rw [first_threshold h]
    linarith only [(SparseEnds.crossing_spec h).2.1]
  have q : refWt n 1 < 1/4 := by
    apply scale_lt a (by norm_num)
    rw [refWt,(sample_spec (junction_pos (by decide : 0 < 1)) a).2,scaled]
    have k : (1429155:ℝ) ≤ n := by exact_mod_cast h
    linarith only [small_junction.2,k]
  obtain ⟨u,v⟩ := first_residual s low (by omega)
  refine ⟨a,by decide,s.pos,low,p,q.le,small_junction.1.le,by linarith only [small_junction.2],
    ?_,?_,?_,?_⟩
  · unfold linearOne
    exact abs_le.mpr (by constructor <;> linarith only [rad_interval])
  · unfold cubicOne
    exact abs_le.mpr (by constructor <;> linarith only [rad_interval])
  · simpa only [err,slope,ite_true] using v
  simpa only [err,slope,ite_true] using
    (u.trans (show threshold n 1^4 ≤ 13*threshold n 1^4 by linarith only [pow_pos s.pos 4]))

def alpha := 4/3+4*rad/9
def beta := -(2/9+16*rad/27)

theorem first_series (h : 1429155 ≤ n) :
    |advance 1-travel n 1-(alpha*refWt n 1+beta*refWt n 1^2)| ≤ 20*refWt n 1^3 := by
  have a : advance 1-travel n 1=offset n 1 (threshold n 1) := by
    unfold travel offset
    ring
  rw [a]
  apply (first_expansion h).conclusion
  · simp only [linearOne,alpha,advance,slope,ite_true,initial,junction_one,rad]
    have e := rad_square
    unfold rad at e
    linarith only [e]
  · simp only [linearOne,cubicOne,beta,slope,ite_true,initial,junction_one,rad]
    have e := rad_square
    unfold rad at e
    linarith only [e]
  simp only [linearOne,cubicOne,slope,ite_true,initial,junction_one,rad]
  have e := rad_square
  have f := rad_interval
  unfold rad at e f
  exact abs_le.mpr (by constructor <;> linarith only [e,f])

theorem second_expansion (h : startN ≤ n) :
    Expansion n 2 (threshold n 2) (-(82/27)) (64/27) := by
  obtain ⟨s,c,_,w⟩ := second h
  have a := (segment h).1
  obtain ⟨q,e⟩ := sample_spec (junction_pos (by decide : 0 < 2)) a
  have g := in_zone h q (by rw [e];norm_num [leftX,junction_two]) e.le
  obtain ⟨u,v⟩ := second_residual c s
  refine ⟨a,by decide,s.pos,by linarith only [c.low],scale_lt a q (w.trans_eq e.symm),
    ?_,by norm_num [junction_two],by norm_num [junction_two],by norm_num,by norm_num,?_,?_⟩
  · unfold refWt
    linarith only [g.low]
  · simpa [err,slope] using v
  simpa [err,slope] using u

theorem second_series (h : startN ≤ n) :
    |travel n 2-(2+11/9*refWt n 2-1520/729*refWt n 2^2)| ≤ 20*refWt n 2^3 := by
  have t := (second_expansion h).conclusion (x:=-(11/9)) (y:=1520/729)
    (by norm_num [advance,slope,junction_two]) (by norm_num [slope,junction_two])
    (by norm_num [slope,junction_two])
  rw [show travel n 2-(2+11/9*refWt n 2-1520/729*refWt n 2^2) =
    -(offset n 2 (threshold n 2)-(-(11/9)*refWt n 2+1520/729*refWt n 2^2)) by
      unfold travel offset
      rw [show advance 2=2 by norm_num [advance,slope]]
      ring, abs_neg]
  exact t

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
