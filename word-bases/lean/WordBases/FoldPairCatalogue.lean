module
public import WordBases.FoldPairMaximum

/-! All complete marked partitions. Split according to the first cell width and its cut. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def first (a k : ℕ) (p : ℕ × Tiles) : Tiles := (a,a+p.1,a+k+1)::p.2

theorem first_inj (a k) : Function.Injective (first a k) := by
  rintro ⟨x,t⟩ ⟨y,s⟩
  simp [first]

def catalogue (a : ℕ) : ℕ → Finset Tiles
  | 0 => {[]}
  | n+1 => (range (n+1)).biUnion fun k =>
      ((range (k+1)) ×ˢ (catalogue (a+k+1) (n-k))).image (first a k)
termination_by n => n
decreasing_by omega

theorem width_le {u : Tiles} (h : covers a b u) (e : a=b) : u=[] := by
  cases u with
  | nil => rfl
  | cons f v =>
    obtain ⟨l,c,r⟩ := f
    rw [covers] at h
    have := cover_end h.2.2.2
    omega

theorem catalogue_mem (n a : ℕ) (s : Tiles) : s∈catalogue a n ↔ covers a (a+n) s := by
  induction n using Nat.strong_induction_on generalizing a s with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [catalogue,mem_singleton,Nat.add_zero]
      exact ⟨fun e => by rw [e,covers],fun h => width_le h rfl⟩
    | succ n =>
      rw [catalogue,mem_biUnion]
      constructor
      · rintro ⟨k,hk,m⟩
        obtain ⟨⟨c,u⟩,e,rfl⟩ := mem_image.mp m
        obtain ⟨p,q⟩ := mem_product.mp e
        have l : c<k+1 := mem_range.mp p
        have z := mem_range.mp hk
        have f := (ih (n-k) (by omega) (a+k+1) u).mp q
        rw [show a+k+1+(n-k)=a+(n+1) by omega] at f
        exact ⟨rfl,by omega,by omega,f⟩
      · cases s with
        | nil => rw [covers];omega
        | cons f t =>
          obtain ⟨l,c,r⟩ := f
          rw [covers]
          have := cover_end (a:=r) (b:=a+(n+1)) (v:=t)
          intro h
          have e := this h.2.2.2
          let k := r-a-1
          have z : a+k+1=r := by unfold k;omega
          refine ⟨k,mem_range.mpr (by omega),mem_image.mpr ⟨(c-a,t),mem_product.mpr
            ⟨mem_range.mpr (by dsimp;omega),?_⟩,?_⟩⟩
          · apply (ih (n-k) (by omega) (a+k+1) t).mpr
            rw [show a+k+1+(n-k)=a+(n+1) by omega,z]
            exact h.2.2.2
          · simp only [first,z,show a+(c-a)=c by omega,show l=a by omega]

theorem by_first (a n : ℕ) :
    #(catalogue a (n+1)) = ∑ k ∈ range (n+1), (k+1)*#(catalogue (a+k+1) (n-k)) := by
  rw [catalogue,card_biUnion]
  · refine sum_congr rfl (fun k hk => ?_)
    rw [card_image_of_injective _ (first_inj _ _),card_product,card_range]
  intro k hk l hl ne
  apply disjoint_left.mpr
  intro s h g
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  obtain ⟨q,_,e⟩ := mem_image.mp g
  simp only [first,List.cons.injEq,Prod.mk.injEq] at e
  omega

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
