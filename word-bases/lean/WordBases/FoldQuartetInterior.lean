module
public import WordBases.FoldQuartetTurn

/-! For a four-site chain the two middle steps are either both double or both single. The intermediate diagonal fixes the number of double routes. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
open Finset
noncomputable section
variable {z x y u v C : ℝ} {B i j a b w k n d q r s : ℕ} {ls : List ℕ} {l m h o c f t : ℕ} {ys : List ℕ}
open Moment SparseEnds
variable {p q₀ : State} {A D L W : ℕ}

def tail (b c : ℕ) : List ℕ := (b+c+1)::gap c [c]

def word (a b c : ℕ) :=
  a::gap a ((a+b+1)::gap b (tail b c))

theorem word_length (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (word a b c).length=a+b+c+1 := by
  rw [word,tail,List.length_cons,gap_size ha,List.length_cons,gap_size hb,
    List.length_cons,gap_size hc,List.length_singleton]
  omega

theorem end_eq (z : ℝ) (hc : 0 < c) (e : p.1+p.2=a+(a+b)+1) :
    flow z (a+b) p.1 p.2 (tail b c)=pairCost z (a+b) c p := by
  exact pair_eq z hc (by omega) (by omega)

theorem interior_eq (z : ℝ) (hb : 0 < b) (hc : 0 < c) (f : p ∈ antidiagonal a) :
    flow z a p.1 p.2 ((a+b+1)::gap b (tail b c)) =
      z^2*((b:ℝ)*z^2)*rate z c + z^2*(rim z c p.1+rim z c p.2) := by
  have e := mem_antidiagonal.mp f
  rw [gap_active z _ hb (by omega : p.1 ≤ a) (by omega : p.2 ≤ a) (by omega)]
  have u : flow z (a+b) p.1 (p.2+(a+b+1)) (tail b c) = z*rim z c p.2 := by
    rw [end_eq (p:=(p.1,p.2+(a+b+1))) z hc (by dsimp;omega)]
    exact pair_one z hc (by dsimp;omega) (by dsimp;omega)
  have v : flow z (a+b) (p.1+(a+b+1)) p.2 (tail b c) = z*rim z c p.1 := by
    rw [end_eq (p:=(p.1+(a+b+1),p.2)) z hc (by dsimp;omega)]
    exact pair_two z hc (by dsimp;omega) (by dsimp;omega)
  have h : ∑ j ∈ range b, flow z (a+b) (a+j+1) (a+b-j) (tail b c) =
      ∑ _j ∈ range b, z^2*rate z c := by
    refine sum_congr rfl fun j hj => ?_
    have k := mem_range.mp hj
    rw [end_eq (p:=(a+j+1,a+b-j)) z hc (by dsimp;omega)]
    exact pair_both z hc (by unfold ready; dsimp;omega)
  rw [u,v,h,sum_const,card_range,nsmul_eq_mul]
  ring

end

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing.Dilute.Correction.FourSite
