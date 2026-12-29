module
public import WordBases.FoldMomentPeak

/-! Complete classification, including the two nonconstant ties at order one and length two. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

variable {v u : List ℕ}

theorem length_two (h : u.length=2) (q : valid 0 0 u) :
    u=[1,1] ∨ u=[2,0] ∨ u=[0,2] := by
  obtain _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩ := u <;> simp at h
  simp only [valid,fits] at q
  simp only [List.cons.injEq,and_true]
  omega

theorem order_one (h : v.length=2) :
    count 1 0 0 0 v=coeff 1 2 ↔ v=[2,2] ∨ v=[1,3] ∨ v=[3,1] := by
  constructor
  · intro hit
    have s : (choices 0 0 0 v).Nonempty := by
      by_contra! miss
      rw [count,miss,sum_empty] at hit
      exact (by decide : 0≠coeff 1 2) hit
    obtain ⟨⟨r,t⟩,p⟩ := s
    obtain ⟨hr,ht,vr,vt,e⟩ := (mem_choices ..).mp p
    have a := length_two (hr.trans h) vr
    have b := length_two (ht.trans h) vt
    subst v
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      first | decide +kernel | exact ((by decide +kernel : ¬ _) hit).elim
  · rintro (rfl|rfl|rfl) <;> decide +kernel

theorem extremal (v : List ℕ) (l : k≤v.length) :
    count k 0 0 0 v ≤ coeff k v.length ∧
    (count k 0 0 0 v=coeff k v.length ↔
      v=List.replicate v.length 2 ∨ k=1 ∧ (v=[1,3] ∨ v=[3,1])) := by
  refine ⟨le ..,?_⟩
  by_cases e : v.length=2 ∧ k=1
  · obtain ⟨e,rfl⟩ := e
    rw [e,order_one e]
    simp
  constructor
  · exact fun h => Or.inl (unique v l (by omega) h)
  · rintro (a|⟨rfl,h|h⟩)
    · exact (congrArg (count k 0 0 0) a).trans (value ..)
    · subst v;decide +kernel
    · subst v;decide +kernel

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
