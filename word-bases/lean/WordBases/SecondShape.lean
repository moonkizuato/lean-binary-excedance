module
public import WordBases.SecondSigns

/-! The last two zero heights of a full word. A primitive row
with exactly two zeros starts with a gap at height 1, 2 or 5. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace Second
variable {h n : ℕ}

def Plain (h n : ℕ) : Prop :=
  (n+1=2^h ∧ lead h n=P) ∨ lead h n=A ∨
  (2≤h ∧ lead h n=B) ∨ (5≤h ∧ lead h n=C)

theorem one_zero (n : ℕ) (cap : n<2^(wt n+1))
    (prim : PrimitiveRow (lead (wt n) n)) : Plain (wt n) n := by
  induction n using Nat.binaryRec with
  | zero => exact .inl ⟨rfl,rfl⟩
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,pow_succ] at cap
      change 2*n+1 < 2^(wt n+1)*2 at cap
      rw [Nat.bit_true,wt_odd,lead_one le_rfl] at prim
      have t := ih (by omega) prim
      rw [Nat.bit_true,wt_odd]
      change Plain (wt n+1) (2*n+1)
      unfold Plain at t ⊢
      rw [lead_one le_rfl,pow_succ]
      rcases t with ⟨a,b⟩|a|⟨a,b⟩|⟨a,b⟩
      · exact .inl ⟨by omega,b⟩
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl ⟨by omega,b⟩))
      exact .inr (.inr (.inr ⟨by omega,b⟩))
    | false =>
      by_cases e : n=0
      · subst n
        exact .inl ⟨rfl,rfl⟩
      have pos := wt_positive e
      rw [Nat.bit_false,wt_even,pow_succ] at cap
      change 2*n<2^wt n*2 at cap
      have t := (Pieces.weight_ceiling (x:=n) (L:=wt n) (by omega)).2 rfl
      rw [Nat.bit_false,wt_even,lead_zero _ pos,Thin.pure rfl t] at prim
      rw [Nat.bit_false,wt_even]
      unfold Plain
      rw [lead_zero _ pos,Thin.pure rfl t]
      rcases Thin.first_height pos prim with g|g|g <;> rw [g]
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl ⟨le_rfl,rfl⟩))
      exact .inr (.inr (.inr ⟨le_rfl,rfl⟩))

def Last (h n k : ℕ) (t : Row) := lead h n=gap k t ∧ (k<h → n%2=1)

inductive Long (h n : ℕ) : Prop
  | x {k : ℕ} (low : 1≤k) (last : Last h n k A)
  | y {k : ℕ} (low : 2≤k) (last : Last h n k B)
  | w {k : ℕ} (low : 5≤k) (last : Last h n k C)

theorem two_zeros (n : ℕ) (cap : n<2^(wt n+2)) (big : 2^(wt n+1)≤n)
    (prim : PrimitiveRow (lead (wt n) n)) : Long (wt n) n := by
  induction n using Nat.binaryRec with
  | zero => exact False.elim (by contradiction)
  | bit b n ih =>
    cases b with
    | true =>
      rw [Nat.bit_true,wt_odd,pow_succ] at cap big
      change 2*n+1 < 2^(wt n+2)*2 at cap
      change 2^(wt n+1)*2 ≤ 2*n+1 at big
      rw [Nat.bit_true,wt_odd,lead_one le_rfl] at prim
      have t := ih (by omega) (by omega) prim
      rw [Nat.bit_true,wt_odd]
      change Long (wt n+1) (2*n+1)
      cases t with
      | x l u => exact .x l ⟨by rw [lead_one le_rfl,u.1],by omega⟩
      | y l u => exact .y l ⟨by rw [lead_one le_rfl,u.1],by omega⟩
      | w l u => exact .w l ⟨by rw [lead_one le_rfl,u.1],by omega⟩
    | false =>
      rw [Nat.bit_false,wt_even,pow_succ] at cap big
      change 2*n<2^(wt n+1)*2 at cap
      change 2^(wt n)*2≤2*n at big
      have pos := wt_positive (show n≠0 by
        have : 0<2^(wt n) := by positivity
        omega)
      rw [Nat.bit_false,wt_even,lead_zero _ pos] at prim
      rw [Nat.bit_false,wt_even]
      have t := one_zero n (by omega) prim.back
      rcases t with ⟨a,b⟩|a|⟨a,b⟩|⟨a,b⟩
      · omega
      · exact .x pos ⟨by rw [lead_zero _ pos,a],by omega⟩
      · exact .y a ⟨by rw [lead_zero _ pos,b],by omega⟩
      exact .w a ⟨by rw [lead_zero _ pos,b],by omega⟩

end Second

end WordBases.Window.Head
