module
public import WordBases.FoldPairWeight

/-! The mass of any fixed signed aggregate is bounded by the sum of squared weights of complete strips. Integer weights include rational tilts after clearing denominators. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path.Shift.Collision
open Finset
variable {n m i j k x y a b r s t w p d : ℕ}

def realizes (ε : ℤ) (v : List ℤ) (p : Tiles × Tiles) :=
  ∃ u t, encodes v.length p.1 u ∧ encodes v.length p.2 t ∧ mix ε u t=v

noncomputable def atom (ε : ℤ) (v : List ℤ) : Finset (Tiles × Tiles) := by
  classical
  exact ((catalogue 0 v.length) ×ˢ (catalogue 0 v.length)).filter (realizes ε v)

variable {ε : ℤ} {v : List ℤ}

theorem in_atom {p : Tiles × Tiles} : p∈atom ε v ↔
    (p∈(catalogue 0 v.length) ×ˢ (catalogue 0 v.length) ∧ realizes ε v p) := by
  classical
  exact mem_filter

theorem same_vector {s : Tiles} {x y : List ℕ} (a : encodes n s x) (b : encodes n s y) :
    x=y := tile_inj 0 0 _ _ (a.1.trans b.1.symm) (a.2.trans b.2.symm)

theorem left_fixed (ne : ε≠0) :
    Set.InjOn Prod.fst (atom ε v : Set (Tiles × Tiles)) := by
  rintro ⟨s,t⟩ h ⟨a,b⟩ k eq
  change s=a at eq
  subst a
  obtain ⟨u,r,au,ar,e⟩ := (in_atom.mp h).2
  obtain ⟨p,q,ap,aq,g⟩ := (in_atom.mp k).2
  have z := same_vector au ap
  subst p
  have f := mix_right ne r q u (ar.1.trans au.1.symm) (aq.1.trans au.1.symm) (e.trans g.symm)
  subst q
  exact Prod.ext rfl (ar.2.symm.trans aq.2)

theorem right_fixed (ε : ℤ) :
    Set.InjOn Prod.snd (atom ε v : Set (Tiles × Tiles)) := by
  rintro ⟨s,t⟩ h ⟨a,b⟩ k eq
  change t=b at eq
  subst b
  obtain ⟨u,r,au,ar,e⟩ := (in_atom.mp h).2
  obtain ⟨p,q,ap,aq,g⟩ := (in_atom.mp k).2
  have z := same_vector ar aq
  subst q
  have f := mix_left ε u p r (au.1.trans ar.1.symm) (ap.1.trans ar.1.symm) (e.trans g.symm)
  subst p
  exact Prod.ext (au.2.symm.trans ap.2) rfl

theorem mass_bound (ne : ε≠0) (v : List ℤ) (weight : Tiles → ℕ) :
    (∑ p ∈ atom ε v, weight p.1*weight p.2) ≤
      ∑ s ∈ catalogue 0 v.length, weight s^2 := by
  exact matching _ _ _ (fun _ h => (in_atom.mp h).1) (left_fixed ne) (right_fixed ε)

theorem atom_le (ne : ε≠0) (v : List ℤ) (h : 0<v.length) :
    #(atom ε v) ≤ Nat.fib (2*v.length) := by
  have a := mass_bound ne v (fun _ => 1)
  simpa [catalogue_count 0 h] using a

theorem rational_mass (ne : ε≠0) (v : List ℤ) (a b : ℕ) :
    let w := fun s : Tiles => a^s.length*b^(v.length-s.length)
    (∑ p ∈ atom ε v, w p.1*w p.2) ≤ ∑ s ∈ catalogue 0 v.length, w s^2 :=
  mass_bound ne v (fun s : Tiles => a^s.length*b^(v.length-s.length))

theorem height_le {s : Tiles} (h : covers a b s) : a+s.length≤b := by
  induction s generalizing a with
  | nil => rw [covers] at h;simp [h]
  | cons p s ih =>
    obtain ⟨l,c,r⟩ := p
    rw [covers] at h
    have := ih h.2.2.2
    rw [List.length_cons]
    omega

theorem mix_zero (u : List ℕ) :
    mix (-1) u u=List.replicate u.length 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [mix,List.zipWith_cons_cons,List.length_cons,List.replicate_succ,← mix,ih]
    simp

theorem difference_peak (h : 0<n) : #(atom (-1) (List.replicate n 0))=Nat.fib (2*n) := by
  apply le_antisymm
  · have e := atom_le (by decide : (-1 : ℤ)≠0) (List.replicate n 0) (by simpa)
    simpa using e
  rw [← catalogue_count 0 h]
  refine card_le_card_of_injOn (fun s => (s,s)) ?_ ?_
  · intro s hs
    have e := (catalogue_mem _ _ _).mp hs
    rw [zero_add] at e
    obtain ⟨u,p,_⟩ := representation e
    apply in_atom.mpr
    rw [List.length_replicate]
    refine ⟨mem_product.mpr ⟨hs,hs⟩,u,u,?_,?_,?_⟩
    · simpa using p
    · simpa using p
    rw [mix_zero,p.1]
  · exact fun _ _ _ _ eq => (Prod.mk.inj eq).1

end WordBases.Pieces.WindowPoly.Path.Shift.Collision
