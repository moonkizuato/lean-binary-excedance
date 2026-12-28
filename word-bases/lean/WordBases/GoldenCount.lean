module
public import WordBases.GoldenShell

/-! Choose exterior and interior marks independently. Within each split both sets of marks can be recovered from the word set. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Golden
open Finset
variable {n m q k a b c d u v i j r s t w : ℕ}

variable {N A E U R D X Y Z P : ℕ}

def domain (t m d : ℕ) :=
  sorted (start t-1) (2*m+1) ×ˢ sorted (free t+d) (2*d+1)

abbrev Codes (m d : ℕ) := (Fin (2*m+1) → ℕ) × (Fin (2*d+1) → ℕ)

def splitSize (m d : ℕ) := m+1+4+(d+1+(d+1))+2+(m+1)

def pack (t : ℕ) (z : Codes m d) : Strip (splitSize m d+1) :=
  shell t (outer (start t) z.1) (inside (tip t) (free t) z.2)

def keyOf (t m d : ℕ) (z : Codes m d) := asPair (pack t z)

theorem built {z : Codes m d} (h : z∈domain t m d) :
    Span 0 (row t+1) (pack t z) := by
  have a := (bounds t).1
  exact shell_span (outer_span (by omega) h.1) (outer_inner (by omega) h.1)
    (inside_span _ h.2) (by omega) (by omega)

theorem distinct (t m d : ℕ) : Set.InjOn (keyOf t m d) (domain t m d) := by
  intro u hu v hv e
  have p := separate ((built hu).asPair_inj (built hv) e)
  exact Prod.ext (outer_inj p.1) (inside_inj hu.2 hv.2 p.2)

theorem splitSize_eq (m d : ℕ) : splitSize m d=2*(m+d)+10 := by
  unfold splitSize
  omega

theorem hits {z : Codes m d} (h : z∈domain t m d)
    (dim : q+(splitSize m d+1)=row t) : keyOf t m d z ∈ keys q (splitSize m d) := by
  have a := (bounds t).1
  exact shell_key (outer_span (by omega) h.1) (outer_inner (by omega) h.1)
    (inside_span _ h.2) (by omega) (by omega) dim

def weightAt (t m d : ℕ) := (start t-1).choose (2*m+1)*(free t+d).choose (2*d+1)

theorem fiber (t m d : ℕ) : (keyOf t m d '' domain t m d).ncard=weightAt t m d := by
  rw [(distinct t m d).ncard_image,domain,Set.ncard_prod,sorted_count,sorted_count]
  rfl

theorem single_split (dim : q+(2*(m+d)+11)=row t) :
    (start t-1).choose (2*m+1)*(free t+d).choose (2*d+1) ≤ (added 0 q (2*(m+d)+10)).ncard := by
  change weightAt t m d ≤ _
  rw [← splitSize_eq,first_count,← fiber]
  apply Set.ncard_le_ncard _ (finite_keys _ _)
  rintro _ ⟨z,h,rfl⟩
  apply hits h
  rw [splitSize_eq]
  exact dim

theorem per_height (dim : q+(2*d+11)=row t) :
    (start t-1)*(free t+d).choose (2*d+1) ≤ (added 0 q (2*d+10)).ncard := by
  simpa only [mul_zero,zero_add,Nat.choose_one_right] using
    single_split (m:=0) (d:=d) (t:=t) (q:=q) (by simpa only [zero_add] using dim)

end WordBases.Pieces.WindowPoly.Path.Shift.Golden
