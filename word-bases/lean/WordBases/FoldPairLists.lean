module
public import WordBases.FoldPairPeak

/-! Count ordered pairs of actual vectors. A positive entry specifies the whole cell length at the current cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

abbrev Vectors := List ℕ × List ℕ

def valid (i a : ℕ) : List ℕ → Prop
  | [] => a=i
  | x::v => fits i a x ∧ valid (i+1) (a+x) v

def put (x y : ℕ) (u : Vectors) : Vectors := (x::u.1,y::u.2)

theorem put_inj (x y : ℕ) : Function.Injective (put x y) := by
  rintro ⟨u,v⟩ ⟨s,t⟩
  simp [put]

def choices (i a b : ℕ) : List ℕ → Finset Vectors
  | [] => if a=i ∧ b=i then {([],[])} else ∅
  | w::v => (range (w+1)).biUnion fun x =>
      if fits i a x ∧ fits i b (w-x) then
        (choices (i+1) (a+x) (b+(w-x)) v).image (put x (w-x))
      else ∅

theorem card_choices (i a b : ℕ) (v : List ℕ) : #(choices i a b v)=ways i a b v := by
  induction v generalizing i a b with
  | nil =>
    rw [choices,ways]
    split <;> simp
  | cons w v ih =>
    rw [choices,ways,card_biUnion]
    · refine sum_congr rfl (fun x hx => ?_)
      split
      · rw [card_image_of_injective _ (put_inj _ _),ih]
      · simp
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro p hs ht
    dsimp only at hs ht
    split at hs
    · split at ht
      · obtain ⟨r,_,rfl⟩ := mem_image.mp hs
        obtain ⟨s,_,e⟩ := mem_image.mp ht
        apply ne
        exact (List.cons.inj (congrArg Prod.fst e)).1.symm
      · simp at ht
    · simp at hs

theorem cons_mem (i a b w x y : ℕ) (v u t : List ℕ) :
    (x::u,y::t)∈choices i a b (w::v) ↔ x+y=w ∧ fits i a x ∧ fits i b y ∧
       (u,t)∈choices (i+1) (a+x) (b+y) v := by
  rw [choices,mem_biUnion]
  constructor
  · rintro ⟨j,hj,h⟩
    have l := mem_range.mp hj
    split at h
    next z =>
      obtain ⟨⟨r,s⟩,hm,e⟩ := mem_image.mp h
      simp only [put,Prod.mk.injEq,List.cons.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := e
      exact ⟨by omega,z.1,z.2,hm⟩
    · simp at h
  · rintro ⟨e,f,g,h⟩
    refine ⟨x,mem_range.mpr (by omega),?_⟩
    rw [show w-x=y by omega,ite_eq_left ⟨f,g⟩]
    exact mem_image.mpr ⟨(u,t),h,rfl⟩

theorem mem_choices (i a b : ℕ) (v u t : List ℕ) :
    (u,t)∈choices i a b v ↔ u.length=v.length ∧ t.length=v.length ∧
       valid i a u ∧ valid i b t ∧ List.zipWith (·+·) u t=v := by
  induction v generalizing i a b u t with
  | nil =>
    rw [choices]
    cases u <;> cases t <;> split <;> simp_all [valid]
  | cons w v ih =>
    cases u with
    | nil =>
      simp [choices,mem_biUnion]
      intro x hx
      split <;> simp [put]
    | cons x u =>
      cases t with
      | nil =>
        simp [choices,mem_biUnion]
        intro j hj
        split <;> simp [put]
      | cons y t =>
        rw [cons_mem,ih]
        simp only [valid,List.length_cons,Nat.succ.injEq,List.zipWith_cons_cons,List.cons.injEq]
        tauto

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
