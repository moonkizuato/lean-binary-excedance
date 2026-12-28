module
public import WordBases.FoldPairCells

/-! Sharp multiplicity of a prescribed pointwise sum of two marked interval partitions, including the equality case. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def encodes (n : ℕ) (s : Tiles) (u : List ℕ) := u.length=n ∧ tiles 0 0 u=s

theorem representation {s : Tiles} (h : covers 0 n s) : ∃! u, encodes n s u := by
  have z : late 0 s := by
    cases s with
    | nil => trivial
    | cons a s => obtain ⟨l,c,r⟩ := a;rw [late];omega
  obtain ⟨u,hu,e⟩ := vector n 0 0 s (by simpa using h) z
  exact ⟨u,⟨hu,e⟩,fun v hv => tile_inj 0 0 v u (hv.1.trans hu.symm) (hv.2.trans e.symm)⟩

def pairs (v : List ℕ) : Set (Tiles × Tiles) :=
  {s | covers 0 v.length s.1 ∧ covers 0 v.length s.2 ∧
    ∃ u t, encodes v.length s.1 u ∧ encodes v.length s.2 t ∧ List.zipWith (·+·) u t=v}

def materialize (u : Vectors) : Tiles × Tiles := (tiles 0 0 u.1,tiles 0 0 u.2)

theorem pairs_eq (v : List ℕ) :
    pairs v=materialize '' (choices 0 0 0 v : Set Vectors) := by
  ext ⟨s,r⟩
  constructor
  · rintro ⟨g,h,u,t,⟨hu,e⟩,⟨ht,f⟩,eq⟩
    have su : valid 0 0 u := (valid_tiles _ _ _).mpr (by rw [hu,e,zero_add];exact g)
    have st : valid 0 0 t := (valid_tiles _ _ _).mpr (by rw [ht,f,zero_add];exact h)
    exact ⟨(u,t),(mem_choices ..).mpr ⟨hu,ht,su,st,eq⟩,by simp [materialize,e,f]⟩
  · rintro ⟨⟨u,t⟩,h,e⟩
    obtain ⟨hu,ht,su,st,eq⟩ := (mem_choices ..).mp h
    obtain ⟨p,q⟩ := Prod.mk.inj e
    change tiles 0 0 u=s at p
    change tiles 0 0 t=r at q
    rw [valid_tiles,hu,p,zero_add] at su
    rw [valid_tiles,ht,q,zero_add] at st
    exact ⟨su,st,u,t,⟨hu,p⟩,⟨ht,q⟩,eq⟩

theorem pairs_finite (v : List ℕ) : (pairs v).Finite := by
  rw [pairs_eq]
  exact (finite_toSet _).image _

theorem pairs_count (v : List ℕ) : (pairs v).ncard=ways 0 0 0 v := by
  have h : Set.InjOn materialize (choices 0 0 0 v : Set Vectors) := by
    rintro ⟨u,t⟩ m ⟨x,y⟩ l e
    have a := (mem_choices ..).mp m
    have b := (mem_choices ..).mp l
    obtain ⟨p,q⟩ := Prod.mk.inj e
    exact Prod.ext (tile_inj 0 0 u x (a.1.trans b.1.symm) p)
      (tile_inj 0 0 t y (a.2.1.trans b.2.1.symm) q)
  rw [pairs_eq,h.ncard_image,Set.ncard_coe_finset,card_choices]

theorem maximum (v : List ℕ) :
    (pairs v).ncard ≤ jac v.length ∧
    ((pairs v).ncard=jac v.length ↔ v=List.replicate v.length 2) := by
  rw [pairs_count]
  exact sharp v

theorem maximum_value (n : ℕ) :
    3*(pairs (List.replicate n 2)).ncard+n%2=2^(n+1)+(1-n%2) := by
  rw [pairs_count,const_two]
  exact jac_closed _

theorem universal (v : List ℕ) : (pairs v).ncard ≤ 2^v.length :=
  (maximum v).1.trans (jac_pow _)

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
