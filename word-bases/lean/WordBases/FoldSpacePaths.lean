module
public import WordBases.FoldSpaceTransfer

/-! The path weight equals the sum over actual interval partitions. An occupied head contributes one or two powers of z. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
open Finset
variable {K : Type*} [Field K]

open Moment

def inc (x : ℕ) := if x=0 then 0 else 1

def flow (z : K) (i a b : ℕ) (v : List ℕ) : K :=
  ∑ p ∈ choices i a b v, z^(occupied p.1+occupied p.2)

def mass (z : K) (v : List ℕ) : K :=
  ∑ p ∈ fiber v, z^(p.1.length+p.2.length)

theorem mass_flow (z : K) (v : List ℕ) : mass z v = flow z 0 0 0 v := by
  rw [mass,fiber,sum_image (mat_inj v)]
  simp only [materialize,tile_length,flow]

theorem flow_nil (z : K) (i a b : ℕ) : flow z i a b []=if a=i ∧ b=i then 1 else 0 := by
  rw [flow,choices]
  split <;> simp [occupied]

def exitWeight (z : K) (i a b x y : ℕ) : K :=
  if fits i a x ∧ fits i b y then z^(inc x+inc y) else 0

theorem flow_cons (z : K) (i a b w : ℕ) (v : List ℕ) :
    flow z i a b (w::v)=∑ x ∈ range (w+1),
       exitWeight z i a b x (w-x) * flow z (i+1) (a+x) (b+(w-x)) v := by
  rw [flow,choices,sum_biUnion]
  · refine sum_congr rfl (fun x hx => ?_)
    rw [exitWeight]
    split
    · rw [sum_image (put_inj _ _).injOn,flow,mul_sum]
      refine sum_congr rfl (fun p hp => ?_)
      simp only [put,occupied,inc,← pow_add]
      congr 1
      omega
    · simp
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro p hs ht
  dsimp only at hs ht
  split at hs
  · split at ht
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hs
      obtain ⟨s,_,e⟩ := mem_image.mp ht
      exact ne (List.cons.inj (congrArg Prod.fst e)).1.symm
    · simp at ht
  · simp at hs

theorem flow_zero (z : K) (i a b : ℕ) (v : List ℕ) :
    flow z i a b (0::v)=flow z (i+1) a b v := by
  rw [flow_cons]
  simp [exitWeight,fits,inc]

theorem flow_invalid (z : K) (i a b : ℕ) (v : List ℕ)
    (bad : a+b+v.sum ≠ 2*(i+v.length)) : flow z i a b v=0 := by
  induction v generalizing a b i with
  | nil =>
    simp only [List.sum_nil,List.length_nil] at bad
    rw [flow_nil,ite_eq_right (by omega)]
  | cons w v ih =>
    simp only [List.sum_cons,List.length_cons] at bad
    rw [flow_cons]
    exact sum_eq_zero (fun x hx => by
      rw [ih _ _ _ (by have := mem_range.mp hx;omega),mul_zero])

theorem mass_invalid (z : K) (v : List ℕ) (bad : v.sum≠2*v.length) : mass z v=0 := by
  rw [mass_flow,flow_invalid z _ _ _ _ (by omega)]

end WordBases.Pieces.WindowPoly.Path.Shift.Collision.Spacing
