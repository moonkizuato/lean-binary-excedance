module
public import WordBases.FoldPairLists

/-! The vector model is equivalent to ordinary partitions into marked intervals. Every complete strip has a unique vector of cell lengths at cuts. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

abbrev Tiles := List (ℕ × ℕ × ℕ)

def tiles (i a : ℕ) : List ℕ → Tiles
  | [] => []
  | x::u => if x=0 then tiles (i+1) a u else (a,i,a+x)::tiles (i+1) (a+x) u

def covers (a b : ℕ) : Tiles → Prop
  | [] => a=b
  | (l,c,r)::u => l=a ∧ l≤c ∧ c<r ∧ covers r b u

theorem index_ge {u : List ℕ} {l c r : ℕ} {v : Tiles}
    (e : tiles i a u=(l,c,r)::v) : i≤c := by
  induction u generalizing i a with
  | nil => simp [tiles] at e
  | cons x u ih =>
    rw [tiles] at e
    split at e
    · have := ih e;omega
    · simp only [List.cons.injEq,Prod.mk.injEq] at e;omega

theorem tile_inj (i a : ℕ) (u v : List ℕ) (h : u.length=v.length)
    (e : tiles i a u=tiles i a v) : u=v := by
  induction u generalizing i a v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have z := Nat.succ.inj h
      rw [tiles,tiles] at e
      split at e <;> split at e
      · exact congrArg₂ List.cons (by omega) (ih _ _ _ z e)
      · have := index_ge e;omega
      · have := index_ge e.symm;omega
      · obtain ⟨p,q⟩ := List.cons.inj e
        simp only [Prod.mk.injEq] at p
        have eq : x=y := by omega
        subst y
        exact congrArg (List.cons x) (ih _ _ _ z q)

theorem valid_tiles (i a : ℕ) (u : List ℕ) :
    valid i a u ↔ covers a (i+u.length) (tiles i a u) := by
  induction u generalizing i a with
  | nil => simp [valid,tiles,covers]
  | cons x u ih =>
    rw [tiles,valid,List.length_cons,show i+(u.length+1)=i+1+u.length by omega]
    by_cases hx : x=0
    · simp [hx,fits,ih]
    rw [ite_eq_right hx,covers,ih]
    simp [fits,hx,and_assoc]

theorem cover_end {v : Tiles} (h : covers a b v) : a≤b := by
  induction v generalizing a with
  | nil => rw [covers] at h;omega
  | cons p v ih =>
    obtain ⟨l,c,r⟩ := p
    rw [covers] at h
    have := ih h.2.2.2
    omega

def late (i : ℕ) : Tiles → Prop
  | [] => True
  | (_,c,_)::_ => i≤c

theorem vector (n i a : ℕ) (v : Tiles) (h : covers a (i+n) v) (l : late i v) :
    ∃ u : List ℕ, u.length=n ∧ tiles i a u=v := by
  induction n generalizing i a v with
  | zero =>
    cases v with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons p v =>
      obtain ⟨x,c,r⟩ := p
      rw [covers] at h
      rw [late] at l
      have := cover_end h.2.2.2
      omega
  | succ n ih =>
    rw [show i+(n+1)=i+1+n by omega] at h
    cases v with
    | nil =>
      obtain ⟨u,hu,e⟩ := ih (i+1) a [] h trivial
      exact ⟨0::u,by simp [hu],by simp [tiles,e]⟩
    | cons p v =>
      obtain ⟨x,c,r⟩ := p
      rw [late] at l
      by_cases z : i=c
      · rw [covers] at h
        have later : late (i+1) v := by
          cases v with
          | nil => trivial
          | cons p v =>
            obtain ⟨o,s,t⟩ := p
            have f := h.2.2.2
            rw [covers] at f
            rw [late]
            omega
        obtain ⟨u,hu,e⟩ := ih (i+1) r v h.2.2.2 later
        refine ⟨(r-a)::u,by simp [hu],?_⟩
        rw [tiles,ite_eq_right (by omega),show a+(r-a)=r by omega,e]
        have : x=a := h.1
        rw [this,z]
      · obtain ⟨u,hu,e⟩ := ih (i+1) a _ h (by rw [late];omega)
        exact ⟨0::u,by simp [hu],by simp [tiles,e]⟩

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
