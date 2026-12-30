module
public import WordBases.FoldQuartetEnergy

/-! Each half of the transfer is the sum of a rectangular contribution and a one-row contribution. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}
variable {E : State → State → Prop} [DecidableRel E] {P : State → Prop} [DecidablePred P]

def half (z : ℝ) (l i a : ℕ) (E : State → State → Prop) [DecidableRel E]
    (P : State → Prop) [DecidablePred P] (q : State) :=
  (if P q then z*entry z l i a else 0) + single z l a E q

theorem half_eq (z : ℝ) (l i a : ℕ) (q : State) :
    z*half z l i a E P q = ∑ p ∈ antidiagonal a, SparseEnds.border z l p *
      ((if ready i p ∧ P q then z^2 else 0)+(if E p q then z else 0)) := by
  unfold half entry single
  rw [sum_filter,mul_sum]
  by_cases c : P q
  · rw [ite_eq_left c,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [c,and_true]
    split_ifs <;> ring
  rw [ite_eq_right c,zero_add,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [c,and_false,ite_false,zero_add]
  split <;> ring

abbrev start (z : ℝ) (l i a : ℕ) := half z l i a (edge i) (past i)
abbrev finish (z : ℝ) (k j m c : ℕ) := half z k m c (rev j m) (ready j)

theorem start_eq (z : ℝ) (l i a : ℕ) (q : State) :
    z*start z l i a q =
      ∑ p ∈ antidiagonal a, SparseEnds.border z l p * move z i p q :=
  half_eq z l i a q

theorem finish_eq (z : ℝ) (k j m c : ℕ) (q : State) :
    z*finish z k j m c q =
      ∑ r ∈ antidiagonal c, bridge z j m q r * SparseEnds.border z k r := by
  rw [finish,half_eq]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_comm,bridge]
  have e : (ready m r ∧ ready j q) ↔ (ready j q ∧ ready m r) := and_comm
  simp only [e,rev]

def digits (l a d w h f o c k : ℕ) : List ℕ :=
  List.replicate l 0 ++ a :: (List.replicate d 0 ++ w :: (List.replicate h 0 ++
    f :: (List.replicate o 0 ++ c :: List.replicate k 0)))

def product (z : ℝ) (l k i j m a s c : ℕ) :=
  ∑ q ∈ antidiagonal s, start z l i a q * finish z k j m c q

theorem mass_product (z : ℝ) (ha : 0 < a) (hw : 0 < w) (hf : 0 < f) (hc : 0 < c)
    (left : l+1+d=i) (next : i+1+h=j) (right : o+1+k=m)
    (e : a+w+f+c=(j+1+m)+(j+1+m)) :
    mass z (digits l a d w h f o c k) = z^2*product z l k i j m a (a+w) c := by
  rw [digits,mass_flow,zeros,zero_add,flow_transfer z _ _ _ _ ha,zero_add,zero_add,product]
  have end_eq (q : State) (hq : q ∈ antidiagonal (a+w)) :
      flow z (i+1) q.1 q.2 (List.replicate h 0 ++ f :: (List.replicate o 0 ++
        c :: List.replicate k 0)) = z*finish z k j m c q := by
    have g : j+1+o+1+k=j+1+m := by omega
    rw [zeros,next,flow_transfer z _ _ _ _ hf,mem_antidiagonal.mp hq,finish_eq,
      ← back_sum z q rfl g e]
    refine sum_congr rfl fun r hr => ?_
    rw [zeros,SparseEnds.last z hc (by rw [mem_antidiagonal.mp hr,e]) g]
  calc
    _ = ∑ p ∈ antidiagonal a, ∑ q ∈ antidiagonal (a+w),
        (SparseEnds.border z l p*move z i p q)*(z*finish z k j m c q) := by
      refine sum_congr rfl fun p hp => ?_
      rw [zeros,left,flow_transfer z _ _ _ _ hw,mem_antidiagonal.mp hp,mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [end_eq q hq,SparseEnds.border,mul_assoc]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_mul,← start_eq]
      ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
