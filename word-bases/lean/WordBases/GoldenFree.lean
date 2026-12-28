module
public import WordBases.GoldenParameters

/-! Deleting one position from each strictly marked cell turns strictly interior cuts into arbitrary integer positions. Alternating marks recover the input. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

variable {B C : Strip (d+1)} {f g : Fin (2*d+1) → ℕ}

theorem lo_room (span : Span 0 a B) (i : Fin (d+1)) : i.val≤(B i).lo := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have eq := span.next i.castSucc i.succ rfl
    have := span.range i.castSucc
    simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
    omega

theorem hi_room (span : Span 0 a B) (i : Fin (d+1)) : (B i).hi+d≤a+i.val := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [span.right (Fin.last d) rfl,Fin.val_last]
  | cast i ih =>
    have e := span.next i.castSucc i.succ rfl
    have := span.range i.succ
    simp only [Fin.val_castSucc,Fin.val_succ] at ih ⊢
    omega

def contract (E : ℕ) (B : Strip (d+1)) : Strip (d+1) := fun i =>
  ⟨E+((B i).lo-i.val),E+((B i).cut-(i.val+1)),E+((B i).hi-(i.val+1))⟩

theorem contracted (E : ℕ) (span : Span 0 (U+d+1) B)
    (p : ∀ i, (B i).lo<(B i).cut) : Span E (E+U) (contract E B) := by
  unfold contract
  constructor
  · intro i
    have := lo_room span i
    have := hi_room span i
    have := p i
    have := span.range i
    dsimp
    omega
  · intro i eq
    rw [span.left i eq];simp
  · intro i eq
    rw [span.right i eq,eq]
    dsimp
    omega
  intro i j eq
  rw [span.next i j eq,eq]

theorem contract_inj (h : Span 0 a B) (u : Span 0 a C)
    (p : ∀ i, (B i).lo<(B i).cut) (q : ∀ i, (C i).lo<(C i).cut) (eq : contract E B=contract E C) :
    B=C := by
  funext i
  have e := congrFun eq i
  have m := lo_room h i
  have l := lo_room u i
  have g := h.range i
  have z := u.range i
  have := p i
  have := q i
  simp only [contract,Cell.mk.injEq] at e
  apply Cell.ext <;> omega

def inside (E U : ℕ) (f : Fin (2*d+1) → ℕ) := contract E (outer (U+d+1) f)

theorem inside_span (E : ℕ) (h : Sorted (U+d) f) : Span E (E+U) (inside E U f) := by
  apply contracted
  · exact outer_span (Nat.succ_pos _) h
  exact outer_inner (Nat.succ_pos _) h

theorem inside_inj (h : Sorted (U+d) f) (l : Sorted (U+d) g)
    (eq : inside E U f=inside E U g) : f=g :=
  outer_inj (contract_inj (outer_span (Nat.succ_pos _) h) (outer_span (Nat.succ_pos _) l)
    (outer_inner (Nat.succ_pos _) h) (outer_inner (Nat.succ_pos _) l) eq)

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
