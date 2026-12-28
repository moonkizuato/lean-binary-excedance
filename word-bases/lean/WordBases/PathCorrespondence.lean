module
public import WordBases.PathMapBack

/-! A common parameter set with two bijections, one to unordered word sets
and one to partial contractions. Both maps preserve the distinguished index. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Path
open SequenceProofs Finset Matrix
variable {n q k w t : ℕ}

variable {M L : ℕ} {r : Fin (k+1)} {d e p g x b : Fin k → ℕ}

variable {a : ℕ}

abbrev ChainData (k : ℕ) := Fin (k+1) × (Fin k → ℕ) × (Fin k → ℕ)

def tagged (M k : ℕ) : Set (ChainData k) :=
  {z | Chain (floorAt z.1) M z.2.1 z.2.2}

def contractions (M k : ℕ) : Set ((Fin k → ℕ) × (Fin k → ℕ)) :=
  {z | Contraction M z.1 z.2}

def asSet (q a : ℕ) (z : ChainData k) :=
  make q (ends z.1 a z.2.2) (cuts z.1 a z.2.1)

def asMap (z : ChainData k) :=
  let p := widths z.2.1 z.2.2
  let g := spaces z.2.1 z.2.2
  (inputs z.1 p g,outputs z.1 p g)

theorem set_bijection (q k : ℕ) (pos : 0<a) (lim : a≤q+k+1) :
    Set.BijOn (asSet q a) (tagged (q+k+1-a) k) (level q k a) := by
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro ⟨r,x,b⟩ (h : Chain (floorAt r) (q+k+1-a) x b)
    exact pattern_sound pos (h.expand pos lim)
  · rintro ⟨r,x,b⟩ (h : Chain (floorAt r) (q+k+1-a) x b)
      ⟨s,u,v⟩ (g : Chain (floorAt s) (q+k+1-a) u v) eq
    have f := pattern_inj (h.expand pos lim) (g.expand pos lim) eq
    obtain ⟨rs,xu,bv⟩ := expand_inj h g pos f
    rw [rs,xu,bv]
  intro S h
  obtain ⟨y,t,⟨hy,hi,ht,r,f,l⟩,eq⟩ := pattern_complete pos h
  obtain ⟨x,b,c,ey,et⟩ := contract (n:=q+k+1) hy hi ht pos f l
  refine ⟨(r,x,b),c,?_⟩
  change make q (ends r a b) (cuts r a x)=S
  rw [ey,et,eq]

theorem Chain.asMap_right (h : Chain (floorAt r) M x b) :
    RightAt (asMap (r,x,b)).1 (asMap (r,x,b)).2 r := h.distances.right

theorem map_bijection (M k : ℕ) : Set.BijOn asMap (tagged M k) (contractions M k) := by
  refine Set.BijOn.mk ?_ ?_ ?_
  · rintro ⟨r,x,b⟩ (h : Chain (floorAt r) M x b)
    exact h.distances.map r
  · rintro ⟨r,x,b⟩ (h : Chain (floorAt r) M x b)
      ⟨s,u,v⟩ (j : Chain (floorAt s) M u v) eq
    have idx := h.asMap_right
    rw [eq] at idx
    have rs := idx.unique j.asMap_right
    subst s
    have e := h.distances.undo r
    have f := j.distances.undo r
    obtain ⟨d,t⟩ := Prod.mk.inj eq
    change inputs r (widths x b) (spaces x b)=inputs r (widths u v) (spaces u v) at d
    change outputs r (widths x b) (spaces x b)=outputs r (widths u v) (spaces u v) at t
    rw [d,t,f.1,f.2] at e
    have z := j.recover
    rw [e.1,e.2,h.recover.1,h.recover.2] at z
    rw [z.1,z.2]
  rintro ⟨d,e⟩ (h : Contraction M d e)
  obtain ⟨r,hr⟩ := h.index
  have c := hr.distances h
  refine ⟨(r,lower (walk d e) (drift r d e),upperEnd (walk d e) (drift r d e)),c.chain,?_⟩
  simp only [asMap,c.recover.1,c.recover.2,(hr.redo h).1,(hr.redo h).2]

/-- The level of magnitude a corresponds to maps on q+k+1-a points of rank k. -/
noncomputable def correspondence (q k : ℕ) (pos : 0<a) (lim : a≤q+k+1) :
    ↥(level q k a) ≃ ↥(contractions (q+k+1-a) k) :=
  ((set_bijection q k pos lim).equiv _).symm.trans ((map_bijection _ _).equiv _)

theorem level_contraction (q k : ℕ) (pos : 0<a) (lim : a≤q+k+1) :
    (level q k a).ncard=(contractions (q+k+1-a) k).ncard :=
  Set.ncard_congr' (correspondence q k pos lim)

end WordBases.Pieces.WindowPoly.Path
