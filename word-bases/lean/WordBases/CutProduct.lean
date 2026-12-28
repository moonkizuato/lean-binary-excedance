module
public import WordBases.ShortCount
public import WordBases.Outside

/-! Exact product at any cut. The second factor uses the actual column
offset. No common suffix of the words in that block is assumed. -/
@[expose] public section
namespace WordBases.Pieces
open SequenceProofs Multiplicity Finset
open scoped ENat
variable {m n : ℕ} {b : Fin m → ℕ} {c : Fin n → ℕ}

/-- The local unit problem in ascending block columns m+1 through m+n. -/
def block (m : ℕ) (c : Fin n → ℕ) : Set (Finset ℕ) :=
  {S | ∃ Y : Fin n → ℕ, (Tiles.diagonal m Y).det^2 = 1 ∧
    (∀ i, wt (Y i) = c i) ∧ S = codes Y}

/-- A common length bound applied to a local block. -/
def bounded (m : ℕ) (c : Fin n → ℕ) (L : ℕ) : Set (Finset ℕ) :=
  {S | S ∈ block m c ∧ ∀ x ∈ S, x < 2^L}

def merge (p : Finset ℕ × Finset ℕ) := p.1 ∪ p.2

def separate (m : ℕ) (S : Finset ℕ) :=
  (S.filter (fun x => wt x < m), S.filter (fun x => m ≤ wt x))

theorem recover (high : ∀ i, m ≤ c i)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ fiber b ×ˢ block m c) :
    separate m (merge p) = p := by
  obtain ⟨S,T⟩ := p
  obtain ⟨⟨X,u,_,rfl⟩,⟨Y,_,y,rfl⟩⟩ := hp
  have lo {x} (h : x ∈ codes X) : wt x < m := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact u.1 i
  have hi {x} (h : x ∈ codes Y) : m ≤ wt x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [y]
    exact high i
  apply Prod.ext
  · ext x
    simp only [separate,merge,mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hy,h⟩
      · exact hx
      · exact (not_lt.mpr (hi hy) h).elim
    · exact fun h => ⟨Or.inl h,lo h⟩
  · ext x
    simp only [separate,merge,mem_filter,mem_union]
    constructor
    · rintro ⟨hx|hy,h⟩
      · exact (not_lt.mpr h (lo hx)).elim
      · exact hy
    · exact fun h => ⟨Or.inr h,hi h⟩

theorem injective_merge (b : Fin m → ℕ) (high : ∀ i, m ≤ c i) :
    Set.InjOn merge (fiber b ×ˢ block m c) := by
  intro p hp q hq e
  rw [← recover high hp,e,recover high hq]

theorem cut (low : ∀ i, b i<m) (stop : ∀ i, c i<m+n) :
    fiber (Fin.append b c) = merge '' (fiber b ×ˢ block m c) := by
  ext S
  constructor
  · rintro ⟨W,u,w,rfl⟩
    let X (i : Fin m) := W (i.castAdd n)
    let Y (j : Fin n) := W (Fin.natAdd m j)
    have eq : Fin.append X Y = W := Fin.append_castAdd_natAdd
    have a (i : Fin m) : wt (X i) = b i := by unfold X; rw [w,Fin.append_left]
    have z (j : Fin n) : wt (Y j) = c j := by unfold Y; rw [w,Fin.append_right]
    obtain ⟨p,q⟩ := (Tiles.append_unit X Y (fun i => (a i).trans_lt (low i))
      (fun j => (z j).trans_lt (stop j))).mp (eq.symm ▸ u)
    exact ⟨(codes X,codes Y),⟨⟨X,p,a,rfl⟩,⟨Y,q,z,rfl⟩⟩,
      (append_codes X Y).symm.trans (congrArg codes eq)⟩
  · rintro ⟨⟨S,T⟩,⟨⟨X,p,a,rfl⟩,⟨Y,q,z,rfl⟩⟩,rfl⟩
    refine ⟨Fin.append X Y,(Tiles.append_unit X Y p.1
      (fun j => (z j).trans_lt (stop j))).mpr ⟨p,q⟩,?_,(append_codes X Y).symm⟩
    intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left,a]
    | right j => rw [Fin.append_right,Fin.append_right,z]

theorem cut_limited (low : ∀ i, b i<m) (stop : ∀ i, c i<m+n) (L : ℕ) :
    limited (Fin.append b c) L = merge '' (limited b L ×ˢ bounded m c L) := by
  ext S
  constructor
  · rintro ⟨h,g⟩
    rw [cut low stop] at h
    obtain ⟨⟨A,B⟩,⟨a,b⟩,rfl⟩ := h
    exact ⟨(A,B),⟨⟨a,fun i k => g i (mem_union.mpr (.inl k))⟩,
      ⟨b,fun i k => g i (mem_union.mpr (.inr k))⟩⟩,rfl⟩
  · rintro ⟨⟨A,B⟩,⟨⟨a,p⟩,⟨d,q⟩⟩,rfl⟩
    refine ⟨?_,?_⟩
    · rw [cut low stop]
      exact ⟨(A,B),⟨a,d⟩,rfl⟩
    · intro x hx
      exact (mem_union.mp hx).elim (p x) (q x)

theorem product (low : ∀ i, b i<m) (high : ∀ i, m ≤ c i) (stop : ∀ i, c i<m+n) :
    (fiber (Fin.append b c)).encard = (fiber b).encard * (block m c).encard := by
  rw [cut low stop,(injective_merge b high).encard_image,Set.encard_prod]

theorem product_limited (low : ∀ i, b i<m) (high : ∀ i, m ≤ c i)
    (stop : ∀ i, c i<m+n) (L : ℕ) :
    (limited (Fin.append b c) L).encard = (limited b L).encard * (bounded m c L).encard := by
  have sub : limited b L ×ˢ bounded m c L ⊆ fiber b ×ˢ block m c :=
    fun _ h => ⟨h.1.1,h.2.1⟩
  rw [cut_limited low stop,((injective_merge b high).mono sub).encard_image,Set.encard_prod]

theorem cut_finite (low : ∀ i, b i<m) (stop : ∀ i, c i<m+n)
    (h : (fiber b).Finite) (g : (block m c).Finite) :
    (fiber (Fin.append b c)).Finite := by
  rw [cut low stop]
  exact (h.prod g).image _

end WordBases.Pieces
