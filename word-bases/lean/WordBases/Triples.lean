module

public import WordBases.Edge

/-! All three-word unimodular families, with no bound on word lengths. -/
@[expose] public section
namespace WordBases
open SequenceProofs

abbrev Triple := ℕ × ℕ × ℕ

/-- One representative per unordered family.  The order records the parity choice. -/
def catalogue : List Triple :=
  [(1,3,0), (1,3,2), (1,3,6), (5,3,0), (5,3,2), (5,3,6),
   (3,6,2), (3,6,10), (3,12,2), (5,6,2), (5,6,4),
   (5,6,10), (5,6,20), (9,12,10), (9,12,136), (9,48,10)]

def listed (x y z : ℕ) : Prop := (x,y,z) ∈ catalogue

def triple (x y z : ℕ) : Prop :=
  ∃ p q r : Pt, Valid p ∧ Valid q ∧ Valid r ∧
    x=p.1 ∧ y=q.1 ∧ z=r.1 ∧ UnitArea p q r

theorem triple.rot {x y z : ℕ} (h : triple x y z) : triple y z x := by
  obtain ⟨p,q,r,hp,hq,hr,ex,ey,ez,u⟩ := h
  exact ⟨q,r,p,hq,hr,hp,ey,ez,ex,u.rot⟩

theorem triple.flip {x y z : ℕ} (h : triple x y z) : triple y x z := by
  obtain ⟨p,q,r,hp,hq,hr,ex,ey,ez,u⟩ := h
  exact ⟨q,p,r,hq,hp,hr,ey,ex,ez,u.flip⟩

private theorem table_hit {p q r : Pt} (hp : Valid p) (hq : Valid q) (hr : Valid r)
    (u : UnitArea p q r) (o : Ordered p q r) : listed p.1 q.1 r.1 := by
  obtain ⟨hx,hy,hz⟩ := o
  obtain ⟨a,rfl⟩ := odd_first hp hx
  obtain ⟨b,rfl⟩ := odd_second hq hy
  cases b with
  | zero =>
    obtain ⟨ha,hc⟩ := edge_codes a hr hz u
    rcases ha with ha|ha <;> rcases hc with hc|hc|hc <;> rw [ha,hc] <;>
      unfold listed <;> decide
  | succ b =>
    rcases even_third hr hz with rfl|⟨v,c,rfl⟩
    · exact (not_origin a b u).elim
    have good : Sieve.Good (a,b,v,c) := u
    have book : ∀ s ∈ Sieve.answers,
        ((Sieve.first s).1,(Sieve.second s).1,(Sieve.third s).1) ∈ catalogue := by decide
    exact book _ (Sieve.complete good)

theorem triple_listed {x y z : ℕ} (h : triple x y z) : InSomeOrder listed x y z := by
  obtain ⟨p,q,r,hp,hq,hr,rfl,rfl,rfl,u⟩ := h
  rcases orient u with e|e|e|e|e|e
  · exact Or.inl (table_hit hp hq hr u e)
  · exact Or.inr (Or.inl (table_hit hq hr hp u.rot e))
  · exact Or.inr (Or.inr (Or.inl (table_hit hr hp hq u.rot.rot e)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (table_hit hq hp hr u.flip e))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (table_hit hr hq hp u.rot.flip e)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (table_hit hp hr hq u.flip.rot e)))))

private def points : List (Pt × Pt × Pt) :=
  [(pt 0 0,pt 1 0,(0,0)), (pt 0 0,pt 1 0,pt 0 1), (pt 0 0,pt 1 0,pt 1 1),
   (pt 2 0,pt 1 0,(0,0)), (pt 2 0,pt 1 0,pt 0 1), (pt 2 0,pt 1 0,pt 1 1)] ++
   Sieve.answers.map (fun s => (Sieve.first s,Sieve.second s,Sieve.third s))

private theorem pt_valid (a b : ℕ) : Valid (pt a b) := Or.inr ⟨a,b,rfl⟩

private theorem points_valid (p q r : Pt) (h : (p,q,r) ∈ points) : Valid p ∧ Valid q ∧ Valid r := by
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      exact ⟨pt_valid _ _,pt_valid _ _,by first | exact pt_valid _ _ | exact Or.inl rfl⟩
  · obtain ⟨s,_,eq⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨pt_valid _ _,pt_valid _ _,pt_valid _ _⟩

theorem listed_triple {x y z : ℕ} (h : listed x y z) : triple x y z := by
  have tab : catalogue = points.map (fun w => (w.1.1,w.2.1.1,w.2.2.1)) := by decide
  have chk : ∀ w ∈ points, UnitArea w.1 w.2.1 w.2.2 := by unfold UnitArea; decide
  unfold listed at h
  rw [tab] at h
  obtain ⟨⟨p,q,r⟩,mem,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨hp,hq,hr⟩ := points_valid p q r mem
  exact ⟨p,q,r,hp,hq,hr,eq.1.symm,eq.2.1.symm,eq.2.2.symm,chk _ mem⟩

theorem triple_iff (x y z : ℕ) : triple x y z ↔ InSomeOrder listed x y z := by
  refine ⟨triple_listed, fun h => ?_⟩
  rcases h with h|h|h|h|h|h
  · exact listed_triple h
  · exact (listed_triple h).rot.rot
  · exact (listed_triple h).rot
  · exact (listed_triple h).flip
  · exact (listed_triple h).flip.rot.rot
  · exact (listed_triple h).rot.rot.flip

/-- Exactly the sixteen triples in the catalogue, up to order. No cutoff is assumed. -/
theorem three_iff (X : Fin 3 → ℕ) :
    Sharp.IsUnitFamily X ↔ InSomeOrder listed (X 0) (X 1) (X 2) := by
  rw [← triple_iff]
  constructor
  · intro h
    obtain ⟨p,hp,ex⟩ := to_point (Nat.le_of_lt_succ (h.1 0))
    obtain ⟨q,hq,ey⟩ := to_point (Nat.le_of_lt_succ (h.1 1))
    obtain ⟨r,hr,ez⟩ := to_point (Nat.le_of_lt_succ (h.1 2))
    exact ⟨p,q,r,hp,hq,hr,ex,ey,ez,(area_iff hp hq hr ex ey ez).mp h⟩
  · rintro ⟨p,q,r,hp,hq,hr,ex,ey,ez,u⟩
    exact (area_iff hp hq hr ex ey ez).mpr u

theorem minimum_three {X : Fin 3 → ℕ} (hw : ∀ i, wt (X i) ≤ 2) :
    Sharp.G X = 24 ↔ InSomeOrder listed (X 0) (X 1) (X 2) := by
  rw [← three_iff, ← Sharp.equality_edge hw]
  have e : Sharp.minimum 3 2 = 24 := by rw [Sharp.minimum_edge]; decide
  rw [e]
  rfl

/-- Distinct unordered orbits. All of the entries contain three distinct codes. -/
theorem catalogue_size :
    catalogue.length = 16 ∧
    (catalogue.map (fun t => ({t.1,t.2.1,t.2.2} : Finset ℕ))).Nodup ∧
    ∀ t ∈ catalogue, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  decide +kernel

/-- For order four above the rank boundary the lower three words come from the same list. -/
theorem minimum_four {r : ℕ} {X : Fin 4 → ℕ}
    (hw : Sharp.MaxWeight X r) (hr : 4 ≤ r) :
    Sharp.G X = Sharp.minimum 4 r ↔ ∃ a, X a = 2^r-1 ∧
      InSomeOrder listed (Sharp.removeAt X a 0) (Sharp.removeAt X a 1) (Sharp.removeAt X a 2) := by
  rw [Sharp.equality_above hw hr]
  simp only [three_iff]

end WordBases
