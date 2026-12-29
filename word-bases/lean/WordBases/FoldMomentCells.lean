module
public import WordBases.FoldMomentSmall

/-! Total height equals the number of occupied sites plus the number of common marks. Transfer to actual interval partitions. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def occupied : List ℕ → ℕ
  | [] => 0
  | x::u => (if x=0 then 0 else 1)+occupied u

theorem occupied_le (v) : occupied v≤v.length := by
  induction v with
  | nil => decide
  | cons x v ih => rw [occupied,List.length_cons];split <;> omega

theorem full (n) : occupied (List.replicate n 2)=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,occupied,ih];simp [Nat.add_comm]

theorem common_le (u t) : common u t ≤ u.length := by
  induction u generalizing t with
  | nil => simp [common]
  | cons x u ih =>
    cases t with
    | nil => simp [common]
    | cons y t =>
      have := ih t
      rw [common,List.length_cons]
      split <;> omega

theorem tile_length (i a u) : (tiles i a u).length=occupied u := by
  induction u generalizing i a with
  | nil => rfl
  | cons x u ih =>
    rw [tiles,occupied]
    split <;> simp [ih,Nat.add_comm]

theorem height (u t : List ℕ) (e : u.length=t.length) :
    occupied u + occupied t = occupied (List.zipWith (·+·) u t) + common u t := by
  induction u generalizing t with
  | nil => cases t <;> simp_all [common,occupied]
  | cons x u ih =>
    cases t with
    | nil => simp at e
    | cons y t =>
      have h := ih t (by simpa using e)
      simp only [List.zipWith_cons_cons,occupied,common]
      split_ifs <;> omega

def fiber (v : List ℕ) := (choices 0 0 0 v).image materialize

theorem fiber_eq (v : List ℕ) : (fiber v : Set (Tiles × Tiles))=pairs v := by
  rw [fiber,coe_image,pairs_eq]

theorem mat_inj (v : List ℕ) : Set.InjOn materialize (choices 0 0 0 v : Set Vectors) := by
  rintro ⟨u,t⟩ m ⟨x,y⟩ l e
  have a := (mem_choices ..).mp m
  have b := (mem_choices ..).mp l
  obtain ⟨p,q⟩ := Prod.mk.inj e
  exact Prod.ext (tile_inj 0 0 u x (a.1.trans b.1.symm) p)
    (tile_inj 0 0 t y (a.2.1.trans b.2.1.symm) q)

theorem height_add {u t v : List ℕ} (h : (u,t) ∈ choices 0 0 0 v) :
    (tiles 0 0 u).length+(tiles 0 0 t).length = occupied v+common u t := by
  obtain ⟨hu,ht,_,_,eq⟩ := (mem_choices ..).mp h
  rw [tile_length,tile_length,height _ _ (hu.trans ht.symm),eq]

def marked (k : ℕ) (v : List ℕ) :=
  ∑ p ∈ fiber v, (p.1.length+p.2.length-occupied v).choose k

theorem marked_eq (k v) : marked k v=count k 0 0 0 v := by
  rw [marked,fiber,sum_image (mat_inj _),count]
  refine sum_congr rfl ?_
  rintro ⟨u,t⟩ h
  simp only [materialize,height_add h,Nat.add_sub_cancel_left]

theorem marked_peak (v : List ℕ) (l : k≤v.length) :
    marked k v ≤ coeff k v.length ∧
    (marked k v=coeff k v.length ↔
      v=List.replicate v.length 2 ∨ k=1 ∧ (v=[1,3] ∨ v=[3,1])) := by
  rw [marked_eq]
  exact extremal v l

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Moment
