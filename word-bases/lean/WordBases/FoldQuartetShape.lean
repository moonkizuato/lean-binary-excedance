module
public import WordBases.FoldQuartetRigid

/-! Read the forced partial sums back into the four digits of the original vector. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

theorem four_shape (e : occupied ls=4) :
    ∃ l a d w h f o c k : ℕ, 0 < a ∧ 0 < w ∧ 0 < f ∧ 0 < c ∧
      ls=digits l a d w h f o c k := by
  obtain ⟨l,a,u,ha,g,rfl⟩ := SparseEnds.extract e
  obtain ⟨d,w,h,f,o,c,k,hw,hf,hc,rfl⟩ := three_shape g
  exact ⟨l,a,d,w,h,f,o,c,k,ha,hw,hf,hc,rfl⟩

theorem word_count (ha : 0 < a) (b : ℕ) (hc : 0 < c) :
    occupied (word a b c)=4 := by
  simp only [word,tail,gap,count_skip,occupied,ite_eq_right ha.ne',ite_eq_right hc.ne',
    Nat.succ_ne_zero,ite_false]

theorem forced_word (h : Zone n z) (len : ls.length=n) (o : occupied ls=4)
    (win : mass z ls=peak z n) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n=a+b+c+1 ∧
      ls=word a b c ∧ peak z n/z^2=score z a b c := by
  have good : ls.sum=2*ls.length := by
    by_contra bad
    rw [mass_invalid z ls bad] at win
    exact (peak_spec h.pos n).1.ne win
  obtain ⟨l,a,d,w,t,f,r,c,k,ha,hw,hf,hc,rfl⟩ := four_shape o
  rw [len] at good
  simp only [digits,List.sum_append,List.sum_replicate,smul_zero,zero_add,List.sum_cons] at good
  simp only [digits,List.length_append,List.length_replicate,List.length_cons] at len
  let i := l+1+d
  let j := i+1+t
  let m := r+1+k
  have e : n=j+1+m := by unfold j m i;omega
  have g : Layout n i j m a c := ⟨by unfold i;omega,by unfold j;omega,
    by unfold m;omega,ha,hc,by omega,e⟩
  have eq := mass_product z ha hw hf hc (rfl : l+1+d=i) (rfl : i+1+t=j) (rfl : r+1+k=m)
    (by omega)
  have p : peak z n/z^2 ≤ product z l k i j m a (a+w) c := by
    rw [div_le_iff₀ (pow_pos h.pos 2),mul_comm,← eq,win]
  obtain ⟨u,v,x,y,q⟩ := rigid h g p
  have i₀ : l+1+d=i := rfl
  have j₀ : i+1+t=j := rfl
  have m₀ : r+1+k=m := rfl
  have same : digits l a d w t f r c k=word a (t+1) c := by
    rw [show d=a-1 by omega,show r=c-1 by omega,show w=a+(t+1)+1 by omega,
      show f=t+1+c+1 by omega,v,y]
    simp [digits,word,gap,tail]
  refine ⟨a,t+1,c,ha,by omega,hc,by omega,same,?_⟩
  rw [← win,same,exact_mass z ha (by omega) hc,mul_div_cancel_left₀ _ (pow_pos h.pos 2).ne']

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
