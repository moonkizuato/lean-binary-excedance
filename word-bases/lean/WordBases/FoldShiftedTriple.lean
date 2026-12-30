module
public import WordBases.FoldShiftedUpper

/-! The optimal three-site vector must be central whenever the weight is at most one thirty-second, with no restriction on the scaled length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds

theorem sum_rate (z : ℝ) (e : i+1+j=n) :
    rate z i+rate z j=scaled n z+4*z-2*z^2 := by
  have h : (i:ℝ)+1+j=n := by exact_mod_cast e
  unfold rate scaled
  linarith only [congrArg (fun x => x*z^2) h]

theorem centered (z : ℝ) (hn : 3 ≤ n) :
    (scaled n z+4*z-2*z^2)^2-z^4 ≤ 4*splitValue z n ∧
    4*splitValue z n ≤ (scaled n z+4*z-2*z^2)^2 := by
  obtain ⟨_,_,g,h,k⟩ := halves hn
  have u : (higher n:ℝ) ≤ SparseEnds.lower n+1 := by exact_mod_cast k
  have v : (SparseEnds.lower n:ℝ) ≤ higher n := by exact_mod_cast h
  have a : 0 ≤ rate z (higher n)-rate z (SparseEnds.lower n) := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg z)]
  have b : rate z (higher n)-rate z (SparseEnds.lower n) ≤ z^2 := by
    unfold rate
    linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg z)]
  have p := pow_le_pow_left₀ a b 2
  rw [← sum_rate z g,splitValue]
  constructor
  · linarith only [p]
  linarith only [sq_nonneg (rate z (higher n)-rate z (SparseEnds.lower n))]

theorem rates_global (hz : 0 < z) (low : z ≤ 1/32) (g : i+1+j=n) (hn : 3 ≤ n) :
    6/5*(rate z i+rate z j) ≤ best z n := by
  by_cases t : SparseEnds.Window z n
  · exact (t.rates low g).trans (le_max_left ..)
  have a : 11/2 < scaled n z := lt_of_not_ge t
  have p : 11/2 ≤ scaled n z+4*z-2*z^2 := by nlinarith
  have q := pow_le_pow_left₀ hz.le low 4
  rw [sum_rate z g]
  apply le_trans _ (le_max_right (side z n) (splitValue z n))
  linarith only [q,(centered z hn).1,p,sq_nonneg (scaled n z+4*z-2*z^2-11/2)]

theorem triple_exact (hz : 0 < z) (low : z ≤ 1/32) (hn : 3 ≤ n) (e : ls.length=n)
    (d : occupied ls=3) (f : mass z ls=peak z n) :
    (ls=challenger (SparseEnds.lower n) (higher n) ∨ ls=challenger (higher n) (SparseEnds.lower n)) ∧
      peak z n/z^2 = splitValue z n := by
  have g := (peak_spec hz n).2.1
  obtain ⟨v,hv,_,a⟩ := exists_best z hn
  have win := (a.mass hn).symm.le.trans (g _ hv)
  have good : ls.sum=2*ls.length := by
    by_contra bad
    rw [← f,mass_invalid z ls bad] at win
    exact (best_pos hz hn).not_ge win
  obtain ⟨l,a,u,w,h,b,k,ha,hw,hb,rfl⟩ := three_shape d
  rw [e] at good
  simp only [shape,List.sum_append,List.sum_replicate,smul_zero,zero_add,List.sum_cons] at good
  simp only [shape,List.length_append,List.length_replicate,List.length_cons] at e
  let i := l+1+u
  let j := h+1+k
  have gl : i+1+j=n := by unfold i j;omega
  have eq := table_eq z ha hw hb (by rfl : l+1+u=i) (by rfl : h+1+k=j) (by omega)
  rw [← f,eq] at win
  obtain ⟨le,bal⟩ := balanced hz gl hn
  obtain ⟨x,y,t,v,r⟩ := table_top hz low ha hb (rates_global hz low gl hn)
    (le.trans (le_max_right ..)) win
  have same : shape l a u w h b k=challenger i j := by
    have ei : l+1+u=i := rfl
    have ej : h+1+k=j := rfl
    rw [challenger,show u=i-1 by omega,show h=j-1 by omega,show w=i+1+j+1 by omega,x,y,t,v]
  have t₁ := le_antisymm le (le_trans (le_max_right ..) r.ge)
  rw [same] at f ⊢
  have hi : 0 < i := by unfold i;omega
  have hj : 0 < j := by unfold j;omega
  rw [challenger_mass z hi hj,mul_assoc] at f
  rw [← f,mul_div_cancel_left₀ _ (pow_pos hz 2).ne']
  refine ⟨?_,t₁⟩
  rcases bal.mp t₁ with ⟨p,q⟩|⟨p,q⟩
  · exact Or.inl (by rw [p,q])
  exact Or.inr (by rw [p,q])

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction
