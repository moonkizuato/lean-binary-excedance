module
public import WordBases.FlatCount

/-! Multiplication of single-zero counts at an internal cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Multiplicity Finset
variable {m n r s : ℕ} {c : Fin n → ℕ} {a : Fin r → ℕ} {b : Fin s → ℕ}

def joinLists (a : Fin r → ℕ) (b : Fin s → ℕ) := Fin.append a (raised r b)

private theorem local_cut_unit (m : ℕ) (X : Fin r → ℕ) (Y : Fin s → ℕ)
    (hx : ∀ i, wt (X i)<m+r) :
    (Tiles.diagonal m (Fin.append X Y)).det^2=1 ↔
      (Tiles.diagonal m X).det^2=1 ∧ (Tiles.diagonal (m+r) Y).det^2=1 := by
  rw [local_cut_det m X Y hx,mul_pow,Int.mul_eq_one_iff_eq_one_or_neg_one]
  exact or_iff_left fun h => by have := sq_nonneg (Tiles.diagonal m X).det;omega

theorem single_join (m : ℕ) (h : ∀ i, a i<r) (b : Fin s → ℕ) :
    single m (joinLists a b) = merge '' (single m a ×ˢ single (m+r) b) := by
  ext S
  constructor
  · rintro ⟨⟨W,d,w,rfl⟩,p⟩
    let X (i : Fin r) := W (i.castAdd s)
    let Y (j : Fin s) := W (Fin.natAdd r j)
    have eq : Fin.append X Y=W := Fin.append_castAdd_natAdd
    have x (i : Fin r) : wt (X i) = raised m a i := by
      unfold X
      rw [w,raised,joinLists,Fin.append_left,raised]
    have y (j : Fin s) : wt (Y j) = raised (m+r) b j := by
      unfold Y
      rw [w,raised,joinLists,Fin.append_right,raised,raised,Nat.add_assoc]
    have lo (i : Fin r) : wt (X i)<m+r := by rw [x,raised];exact Nat.add_lt_add_left (h i) _
    obtain ⟨dx,dy⟩ := (local_cut_unit m X Y lo).mp (by rw [eq,d])
    have code : codes W = codes X ∪ codes Y := by rw [← append_codes,eq]
    refine ⟨(codes X,codes Y),⟨⟨⟨X,dx,x,rfl⟩,?_⟩,⟨⟨Y,dy,y,rfl⟩,?_⟩⟩,code.symm⟩
    · intro i hi;exact p i (by rw [code];exact mem_union.mpr (.inl hi))
    · intro i hi;exact p i (by rw [code];exact mem_union.mpr (.inr hi))
  · rintro ⟨⟨_,_⟩,⟨⟨⟨X,dx,x,rfl⟩,px⟩,⟨⟨Y,dy,y,rfl⟩,py⟩⟩,rfl⟩
    have lo (i : Fin r) : wt (X i)<m+r := by rw [x,raised];exact Nat.add_lt_add_left (h i) _
    refine ⟨⟨Fin.append X Y,(local_cut_unit m X Y lo).mpr ⟨dx,dy⟩,?_,(append_codes X Y).symm⟩,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left,x,raised,raised,joinLists,Fin.append_left]
      | right j => rw [Fin.append_right,y,raised,raised,joinLists,Fin.append_right,raised,Nat.add_assoc]
    intro i hi
    exact (mem_union.mp hi).elim (px i) (py i)

private theorem separate_join (m : ℕ) (h : ∀ i, a i<r)
    {p : Finset ℕ × Finset ℕ} (hp : p ∈ single m a ×ˢ single (m+r) b) :
    separate (m+r) (merge p)=p := by
  obtain ⟨S,T⟩ := p
  obtain ⟨⟨⟨X,_,x,rfl⟩,_⟩,⟨⟨Y,_,y,rfl⟩,_⟩⟩ := hp
  have lo {t} (u : t ∈ codes X) : wt t < m+r := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    rw [x,raised];exact Nat.add_lt_add_left (h i) _
  have hi {t} (u : t ∈ codes Y) : m+r ≤ wt t := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    rw [y,raised];omega
  apply Prod.ext
  · ext t
    simp only [separate,merge,mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun q => (not_lt.mpr (hi q)) h.2),
      fun u => ⟨Or.inl u,lo u⟩⟩
  · ext t
    simp only [separate,merge,mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun q => (not_lt.mpr h.2) (lo q)),
      fun u => ⟨Or.inr u,hi u⟩⟩

theorem single_product (m : ℕ) (h : ∀ i, a i<r) (b : Fin s → ℕ) :
    (single m (joinLists a b)).ncard =
      (single m a).ncard * (single (m+r) b).ncard := by
  have inj : Set.InjOn merge (single m a ×ˢ single (m+r) b) := by
    intro p hp q hq e
    rw [← separate_join m h hp,e,separate_join m h hq]
  rw [single_join m h b,inj.ncard_image,Set.ncard_prod]

theorem zero_le_offset (m : ℕ) (h : ∀ i, c i<n) :
    (single 0 c).ncard ≤ (single m c).ncard := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have t := Set.ncard_le_ncard (single_lift h m) (single_finite h _)
    rw [up_injective.injOn.ncard_image] at t
    exact ih.trans t

end WordBases.Pieces.WindowPoly
