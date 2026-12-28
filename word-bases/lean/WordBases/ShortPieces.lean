module
public import WordBases.Gap

/-! A profile passes the short-piece test when its first piece has length
at most four and every subsequent piece has length at most three.
Here the count is independent of the analytic finiteness argument. -/
@[expose] public section
namespace WordBases.Pieces
open Profiles Multiplicity
variable {m k : ℕ} {a : Fin m → ℕ} {b : Fin (m+k) → ℕ}

/-- Every window of three consecutive indices starting at a positive
index contains a cut, with the last index of the window denoted by j. -/
def Short {m : ℕ} (a : Fin m → ℕ) : Prop :=
  a ∈ allowed m ∧ ∀ j : Fin m, 3 ≤ j.val →
    ∃ i : Fin m, i.val ≤ j.val ∧ j.val ≤ i.val + 2 ∧ a i = i.val

theorem Short.base (p : m≤4) (h : a ∈ allowed m) : Short a := by
  refine ⟨h,fun j hj => ⟨j,le_rfl,by omega,?_⟩⟩
  have := h.2 j
  omega

/-- The translated triple (1,2,2). -/
def mixed (a : Fin m → ℕ) : Fin (m+3) → ℕ :=
  Fin.append a (fun i => if i.val=0 then m+1 else m+2)

theorem mixed_allowed (h : a ∈ allowed m) : mixed a ∈ allowed (m+3) := by
  constructor
  · intro i j le
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [mixed,Fin.append_left,Fin.append_right] <;>
      simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd] at le
    · exact h.1 le
    · rename_i i _
      have := h.2 i
      split <;> omega
    · omega
    · split <;> split <;> omega
  · intro i
    cases i using Fin.addCases with
    | left i =>
      rw [mixed,Fin.append_left,Fin.val_castAdd]
      have := h.2 i
      omega
    | right i =>
      rw [mixed,Fin.append_right,Fin.val_natAdd]
      split <;> omega

theorem Short.join (ha : Short a) (lo : 1≤m) (len : k≤3) (ok : b ∈ allowed (m+k))
    (prior : ∀ i : Fin m, b (i.castAdd k) = a i) : Short b := by
  refine ⟨ok,?_⟩
  intro j hj
  by_cases before : j.val < m
  · obtain ⟨i,le,ge,cut⟩ := ha.2 ⟨j.val,before⟩ hj
    exact ⟨i.castAdd k,le,ge,(prior i).trans cut⟩
  by_cases last : j.val+1=m+k
  · have := ok.2 j
    exact ⟨j,le_rfl,by omega,by omega⟩
  let i : Fin m := ⟨m-1,by omega⟩
  have val : i.val=m-1 := rfl
  have lim := ha.1.2 i
  refine ⟨i.castAdd k,?_,?_,?_⟩
  · rw [Fin.val_castAdd]; omega
  · rw [Fin.val_castAdd]; omega
  · rw [prior,Fin.val_castAdd]; omega

theorem Short.eqTail (ha : Short a) (lo : 1≤m) (pos : 1≤k) (len : k≤3) :
    Short (extend a k) :=
  ha.join lo len (extend_allowed ha.1 pos) (fun _ => Fin.append_left ..)

theorem Short.mixTail (ha : Short a) (lo : 1≤m) : Short (mixed a) :=
  ha.join lo le_rfl (mixed_allowed ha.1) (fun _ => Fin.append_left ..)

def take (b : Fin (m+k) → ℕ) : Fin m → ℕ := fun i => b (i.castAdd k)

theorem Short.take (hb : Short b) (lo : 1≤m)
    (cut : b ⟨m-1,by omega⟩ = m-1) : Short (Pieces.take (m:=m) (k:=k) b) := by
  constructor
  · constructor
    · exact fun {_ _} le => hb.1.1 (show Fin.castAdd k _ ≤ Fin.castAdd k _ from le)
    intro i
    have e := hb.1.1 (show i.castAdd k ≤ (⟨m-1,by omega⟩ : Fin (m+k)) by
      change i.val ≤ m-1; omega)
    rw [cut] at e
    exact ⟨(hb.1.2 (i.castAdd k)).1,by unfold Pieces.take; omega⟩
  · intro j hj
    obtain ⟨i,le,ge,eq⟩ := hb.2 (j.castAdd k) hj
    rw [Fin.val_castAdd] at le ge
    refine ⟨⟨i.val,by omega⟩,le,ge,?_⟩
    exact eq

theorem split_eq (last : ∀ i : Fin k, b (Fin.natAdd m i) = m+k-1) :
    extend (take (m:=m) (k:=k) b) k = b := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [extend,Fin.append_left]; rfl
  | right i => rw [extend,Fin.append_right,last]

theorem split_mix {b : Fin (m+3) → ℕ}
    (last : ∀ i : Fin 3, b (Fin.natAdd m i) = if i.val=0 then m+1 else m+2) :
    mixed (take (m:=m) (k:=3) b) = b := by
  funext i
  cases i using Fin.addCases with
  | left i => rw [mixed,Fin.append_left]; rfl
  | right i => rw [mixed,Fin.append_right,last]


/-- For lengths above four, the previous cut is one, two or three steps
before the last one. Only the third case admits two shapes. -/
theorem Short.cases_last {n : ℕ} {w : Fin (n+5) → ℕ} (hw : Short w) :
    (∃ a : Fin (n+4) → ℕ, Short a ∧ extend a 1 = w) ∨
    (∃ a : Fin (n+3) → ℕ, Short a ∧ extend a 2 = w) ∨
    (∃ a : Fin (n+2) → ℕ, Short a ∧ extend a 3 = w) ∨
    (∃ a : Fin (n+2) → ℕ, Short a ∧ mixed a = w) := by
  let p (j : ℕ) (hj : j < n+5) : Fin (n+5) := ⟨j,hj⟩
  have bounds (j : ℕ) (hj : j < n+5) : j ≤ w (p j hj) ∧ w (p j hj) < n+5 :=
    hw.1.2 (p j hj)
  have z : w (p (n+4) (by omega))=n+4 := by have := bounds (n+4) (by omega); omega
  have y := bounds (n+3) (by omega)
  have x := bounds (n+2) (by omega)
  by_cases last : w (p (n+3) (by omega))=n+3
  · left
    have e : w ⟨n+4-1,by omega⟩=n+4-1 := last
    refine ⟨_,Short.take (m:=n+4) (k:=1) hw (by omega) e,split_eq ?_⟩
    intro i
    rw [Subsingleton.elim i 0]
    exact z
  right
  have yy : w (p (n+3) (by omega))=n+4 := by omega
  by_cases prev : w (p (n+2) (by omega))=n+2
  · left
    have e : w ⟨n+3-1,by omega⟩=n+3-1 := prev
    refine ⟨_,Short.take (m:=n+3) (k:=2) hw (by omega) e,split_eq ?_⟩
    intro i
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact yy
    · exact z
  right
  have e : w ⟨n+2-1,by omega⟩=n+2-1 := by
    obtain ⟨i,h1,h2,h3⟩ := hw.2 (p (n+3) (by omega)) (show 3≤n+3 by omega)
    change i.val ≤ n+3 at h1
    change n+3 ≤ i.val+2 at h2
    have cases : i=p (n+1) (by omega) ∨ i=p (n+2) (by omega) ∨ i=p (n+3) (by omega) := by
      simp only [p,Fin.ext_iff]; omega
    rcases cases with h|h|h <;> rw [h] at h3
    · exact h3
    · exact (prev h3).elim
    · exact (last h3).elim
  have short := Short.take (m:=n+2) (k:=3) hw (by omega) e
  rcases (show w (p (n+2) (by omega))=n+4 ∨ w (p (n+2) (by omega))=n+3 by omega) with eq|eq
  · left
    refine ⟨_,short,split_eq ?_⟩
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact eq
    · exact yy
    · exact z
  · right
    refine ⟨_,short,split_mix ?_⟩
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact eq
    · exact yy
    · exact z

end WordBases.Pieces
