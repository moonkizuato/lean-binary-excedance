module

public import WordBases.Sieve

/-! The parity of the triangle permits one of six row orders. -/
@[expose] public section
namespace WordBases

def InSomeOrder {α : Type} (P : α → α → α → Prop) (x y z : α) : Prop :=
  P x y z ∨ P y z x ∨ P z x y ∨ P y x z ∨ P z y x ∨ P x z y

theorem InSomeOrder.rot {α : Type} {P : α → α → α → Prop} {x y z : α}
    (h : InSomeOrder P x y z) : InSomeOrder P y z x := by
  unfold InSomeOrder at *
  tauto

theorem InSomeOrder.flip {α : Type} {P : α → α → α → Prop} {x y z : α}
    (h : InSomeOrder P x y z) : InSomeOrder P y x z := by
  unfold InSomeOrder at *
  tauto

theorem UnitArea.rot {p q r : Pt} (h : UnitArea p q r) : UnitArea q r p := by
  rwa [UnitArea, area_rot]

theorem UnitArea.flip {p q r : Pt} (h : UnitArea p q r) : UnitArea q p r := by
  unfold UnitArea at *
  rw [area_swap]
  omega

def Ordered (p q r : Pt) : Prop := p.1%2 = 1 ∧ q.2%2 = 1 ∧ r.1%2 = 0

private theorem parityTable :
    ∀ x y u v a b : Fin 2,
    let p : Pt := (x.val,y.val)
    let q : Pt := (u.val,v.val)
    let r : Pt := (a.val,b.val)
    ((pos p q r % 2 = (neg p q r + 1) % 2) ∨
      (neg p q r % 2 = (pos p q r + 1) % 2)) → InSomeOrder Ordered p q r := by
  unfold InSomeOrder Ordered
  decide +kernel

private def rem (n : ℕ) : Fin 2 := ⟨n%2, Nat.mod_lt _ (by decide)⟩
private def small (p : Pt) : Pt := ((rem p.1).val,(rem p.2).val)
private theorem cong_small (p : Pt) : Sieve.Cong 2 (small p) p := by
  simp [Sieve.Cong,small,rem,Nat.ModEq]

theorem orient {p q r : Pt} (h : UnitArea p q r) : InSomeOrder Ordered p q r := by
  have h2 := Sieve.test_pass (cong_small p) (cong_small q) (cong_small r) h
  have e := parityTable (rem p.1) (rem p.2) (rem q.1) (rem q.2) (rem r.1) (rem r.2) h2
  simpa only [InSomeOrder, Ordered, rem, Nat.mod_mod] using e

theorem odd_first {p : Pt} (hp : Valid p) (ho : p.1 % 2 = 1) :
    ∃ a, p = pt a 0 := by
  rcases hp with rfl | ⟨a,b,rfl⟩
  · contradiction
  cases b with
  | zero => exact ⟨a,rfl⟩
  | succ b =>
    change ((2*powCode a+1)*2^(b+1))%2 = 1 at ho
    rw [pow_succ, ← mul_assoc] at ho
    omega

theorem odd_second {p : Pt} (hp : Valid p) (ho : p.2 % 2 = 1) :
    ∃ b, p = pt 1 b := by
  rcases hp with rfl | ⟨a,b,rfl⟩
  · contradiction
  cases a with
  | zero => simp [pt,powCode] at ho
  | succ a =>
    cases a with
    | zero => exact ⟨b,rfl⟩
    | succ a =>
      change (2^(a+1)*3^b)%2 = 1 at ho
      rw [pow_succ', mul_assoc] at ho
      omega

theorem even_third {p : Pt} (hp : Valid p) (ho : p.1 % 2 = 0) :
    p=(0,0) ∨ ∃ a b, p = pt a (b+1) := by
  rcases hp with rfl | ⟨a,b,rfl⟩
  · exact Or.inl rfl
  cases b with
  | zero =>
    change ((2*powCode a+1)*2^0)%2 = 0 at ho
    rw [pow_zero,mul_one] at ho
    omega
  | succ b => exact Or.inr ⟨a,b,rfl⟩

end WordBases
