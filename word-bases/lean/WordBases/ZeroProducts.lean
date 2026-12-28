module
public import WordBases.SecondLists
public import WordBases.SingleJump

/-! Count actual word sets when the length allowance is measured
from each word's weight. Repeated equal triples give an exact power. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset
variable {m n : ℕ} {b : Fin m → ℕ} {c : Fin n → ℕ}

def withZeros (b : Fin m → ℕ) (z : ℕ) :=
  {S ∈ fiber b | ∀ x ∈ S, x < 2^(wt x+z)}

def localZeros (m : ℕ) (c : Fin n → ℕ) (z : ℕ) :=
  {S ∈ block m c | ∀ x ∈ S, x < 2^(wt x+z)}

theorem zeros_product (low : ∀ i, b i<m) (high : ∀ i, m ≤ c i)
    (stop : ∀ i, c i<m+n) (z : ℕ) :
    (withZeros (Fin.append b c) z).ncard =
      (withZeros b z).ncard * (localZeros m c z).ncard := by
  have sub : withZeros b z ×ˢ localZeros m c z ⊆ fiber b ×ˢ block m c :=
    fun _ h => ⟨h.1.1,h.2.1⟩
  rw [← Set.ncard_prod,← ((injective_merge b high).mono sub).ncard_image]
  congr 1
  ext S
  constructor
  · rintro ⟨q,g⟩
    rw [cut low stop] at q
    obtain ⟨⟨A,B⟩,⟨a,t⟩,rfl⟩ := q
    exact ⟨(A,B),⟨⟨a,fun i k => g i (mem_union.mpr (.inl k))⟩,
      ⟨t,fun i k => g i (mem_union.mpr (.inr k))⟩⟩,rfl⟩
  · rintro ⟨⟨A,B⟩,⟨⟨a,p⟩,⟨d,q⟩⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [cut low stop]
      exact ⟨(A,B),⟨a,d⟩,rfl⟩
    intro x hx
    exact (mem_union.mp hx).elim (p x) (q x)

def tower : (a : ℕ) → Fin (3*a) → ℕ
  | 0 => Fin.elim0
  | a+1 => Fin.append (tower a) (terminal false (3*a))

theorem tower_lt (a : ℕ) (i : Fin (3*a)) : tower a i<3*a := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [tower]
    change Fin.append (tower a) (terminal false (3*a)) i<3*a+3
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left];have := ih i; omega
    | right i =>
      change Fin.append (tower a) (terminal false (3*a)) (Fin.natAdd (3*a) i) < 3*a+3
      rw [Fin.append_right]
      have := terminal_top false (3*a) i
      omega

theorem local_equal_zeros (m z : ℕ) :
    localZeros m (terminal false m) z=bounded m (terminal false m) (m+2+z) := by
  have e {S : Finset ℕ} (t : S ∈ block m (terminal false m)) (x : ℕ) (hx : x ∈ S) :
      wt x=m+2 := by
    obtain ⟨W,_,w,rfl⟩ := t
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact w i
  ext S
  constructor
  · exact fun a => ⟨a.1,fun x hx => by rw [← e a.1 x hx]; exact a.2 x hx⟩
  exact fun a => ⟨a.1,fun x hx => by rw [e a.1 x hx]; exact a.2 x hx⟩

theorem tower_power (a z : ℕ) (hz : z=1 ∨ z=2) :
    (withZeros (tower a) z).ncard = (if z=1 then 1 else 4)^a := by
  induction a with
  | zero =>
    have e : withZeros (tower 0) z = {∅} := by
      ext S
      constructor
      · rintro ⟨⟨W,_,_,rfl⟩,_⟩
        simp [codes]
      rintro (rfl : S=∅)
      refine ⟨⟨Fin.elim0,?_,fun i => Fin.elim0 i,?_⟩,by simp⟩
      · rw [unit_iff_blocks]
        exact ⟨fun i => Fin.elim0 i,by simp⟩
      simp [codes]
    simp [e]
  | succ a ih =>
    rw [tower,zeros_product (c:=terminal false (3*a)) (tower_lt a) (fun i => show 3*a≤3*a+2 by omega)
      (fun i => show 3*a+2<3*a+3 by omega),ih,local_equal_zeros,pow_succ]
    rcases hz with rfl|rfl
    · rw [thin_count]; rfl
    rw [equal_four_count]; rfl

end WordBases.Pieces
