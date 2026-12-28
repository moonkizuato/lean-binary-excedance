module
public import WordBases.Orders4

/-! The common output of the two finite sieves. This file proves that all
possible lifts of a signed record in the table are accounted for. -/
@[expose] public section
namespace WordBases
namespace Large

abbrev Signed := ℤ × Triple × Triple × Triple × Triple

def shortList : List Signed :=
  [(-1,(0,0,0),(1,1,0),(0,0,1),(1,0,1)),
   (-1,(0,3,0),(1,2,0),(1,0,2),(1,1,1)),
   (-1,(1,0,0),(0,1,0),(1,1,0),(0,0,1)),
   (1,(0,0,0),(0,1,0),(1,1,0),(0,0,1)),
   (1,(0,0,0),(1,0,0),(0,0,1),(1,0,1)),
   (1,(0,0,0),(1,0,0),(0,1,0),(0,0,1)),
   (1,(0,1,0),(1,1,0),(0,0,1),(0,1,1)),
   (1,(0,1,0),(1,1,0),(0,0,1),(0,2,1)),
   (1,(0,1,0),(1,1,0),(0,0,1),(1,0,1)),
   (1,(0,2,0),(1,1,0),(0,0,2),(0,1,1)),
   (1,(1,0,0),(0,1,0),(0,0,1),(0,1,1)),
   (1,(1,0,0),(0,1,0),(0,0,1),(0,2,1)),
   (1,(1,0,0),(0,1,0),(0,0,1),(1,0,1)),
   (1,(1,0,0),(0,1,0),(0,0,2),(0,1,1)),
   (1,(1,0,0),(0,1,0),(0,0,2),(1,0,2)),
   (1,(1,0,0),(0,1,0),(1,2,0),(0,0,1)),
   (1,(1,0,0),(0,3,0),(0,0,1),(0,1,1)),
   (1,(2,0,0),(0,2,0),(1,1,0),(0,0,1)),
   (1,(2,0,0),(0,2,0),(3,3,0),(0,0,1)),
   (1,(2,0,0),(0,4,0),(1,1,0),(0,0,1)),
   (1,(3,0,0),(0,2,0),(2,0,1),(2,1,1))]

def longList : List Signed :=
  [(-1,(0,0,0),(1,0,0),(51839,51842,0),(51842,51841,51839)),
   (-1,(0,0,0),(1,1,0),(51835,0,1),(51837,1,1)),
   (-1,(0,0,0),(1,1,0),(51839,0,1),(51839,1,1)),
   (-1,(0,0,0),(51841,1,0),(0,0,1),(51841,0,1)),
   (-1,(1,0,0),(0,1,0),(51841,1,0),(51840,0,1)),
   (-1,(51840,0,0),(0,51841,0),(1,51840,0),(51840,0,1)),
   (1,(0,0,0),(0,1,0),(51841,1,0),(51840,0,1)),
   (1,(0,0,0),(1,0,0),(51835,0,1),(51837,1,1)),
   (1,(0,0,0),(1,0,0),(51839,0,1),(51839,1,1)),
   (1,(0,0,0),(1,0,0),(51840,1,0),(51840,0,1)),
   (1,(0,0,0),(51841,0,0),(0,0,1),(51841,0,1)),
   (1,(0,0,0),(51841,0,0),(0,1,0),(51840,0,1)),
   (1,(0,0,0),(51841,0,0),(51840,1,0),(0,0,1)),
   (1,(0,1,0),(51841,1,0),(0,0,1),(51841,0,1)),
   (1,(1,0,0),(0,1,0),(51841,2,0),(51840,0,1)),
   (1,(51841,0,0),(0,1,0),(0,0,1),(51841,0,1))]

def reduce (n : ℕ) := if n < 9 then n else 9 + (n-9)%51840
def red (w : Triple) : Triple := (reduce w.1,reduce w.2.1,reduce w.2.2)

theorem reduce_small {x r : ℕ} (h : reduce x = r) (hr : r < 9) : x = r := by
  unfold reduce at h
  split at h <;> omega

theorem reduce_large {x r : ℕ} (h : reduce x = r) (hr : 32 ≤ r) : 32 ≤ x := by
  unfold reduce at h
  split at h <;> omega

private theorem multiple {x : ℕ} (h : reduce x = 51840) :
    ∃ u, x = 51840*(u+1) := by
  unfold reduce at h
  refine ⟨(x-9)/51840,?_⟩
  split at h <;> omega

private theorem following {x : ℕ} (h : reduce x = 51841) :
    ∃ u, x = 51840*(u+1)+1 := by
  unfold reduce at h
  refine ⟨(x-9)/51840,?_⟩
  split at h <;> omega

def tiny (w : Triple) : Prop := w.1 < 9 ∧ w.2.1 < 9 ∧ w.2.2 < 9
def orbit (q : Signed) :=
  codes (words q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

private theorem tiny_exact (w : Triple) (h : tiny (red w)) : red w = w := by
  rcases w with ⟨a,b,c⟩
  change reduce a < 9 ∧ reduce b < 9 ∧ reduce c < 9 at h
  exact Prod.ext (reduce_small rfl h.1).symm
    (Prod.ext (reduce_small rfl h.2.1).symm (reduce_small rfl h.2.2).symm)

set_option maxHeartbeats 2000000 in
theorem short_check :
    ∀ q ∈ shortList, tiny q.2.1 ∧ tiny q.2.2.1 ∧ tiny q.2.2.2.1 ∧ tiny q.2.2.2.2 ∧
      ∃ t ∈ level4, orbit q = codes (family4 t) := by
  unfold tiny
  decide +kernel

theorem short_complete {s : ℤ} {a b c d : Triple}
    (h : (s,red a,red b,red c,red d) ∈ shortList) :
    ∃ t ∈ level4, codes (words a b c d) = codes (family4 t) := by
  obtain ⟨ha,hb,hc,hd,t,ht,e⟩ := short_check _ h
  refine ⟨t,ht,?_⟩
  change codes (words (red a) (red b) (red c) (red d)) = _ at e
  rwa [tiny_exact a ha,tiny_exact b hb,tiny_exact c hc,tiny_exact d hd] at e

set_option maxHeartbeats 3000000 in
theorem long_rejected {s : ℤ} {A B C D : Triple}
    (h : (s,red A,red B,red C,red D) ∈ longList) : det4 A B C D ≠ s := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,e,f⟩ := B
  obtain ⟨g,h,i⟩ := C
  obtain ⟨j,k,l⟩ := D
  simp only [longList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,red] at h
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hi (by decide)]
    exact branch72 g h j k l (reduce_large hg (by decide)) (reduce_large hh (by decide)) (reduce_large hj (by decide)) (reduce_large hk (by decide)) (reduce_large hl (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch17 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch17 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch22 d j (reduce_large hd (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch38 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    obtain ⟨i₁,rfl⟩ := multiple ha
    obtain ⟨i₂,rfl⟩ := following he
    obtain ⟨i₃,rfl⟩ := multiple hh
    exact mixed i₁ i₂ i₃ j (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch13 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch14 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch14 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch16 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch19 d j (reduce_large hd (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch20 d j (reduce_large hd (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hj (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch21 d g (reduce_large hd (by decide)) (reduce_large hg (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch28 d j (reduce_large hd (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small ha (by decide),
        reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch39 g j (reduce_large hg (by decide)) (reduce_large hj (by decide))
  · obtain ⟨hs,⟨ha,hb,hc⟩,⟨hd,he,hf⟩,⟨hg,hh,hi⟩,⟨hj,hk,hl⟩⟩ := e
    subst s
    rw [reduce_small hb (by decide),
        reduce_small hc (by decide),
        reduce_small hd (by decide),
        reduce_small he (by decide),
        reduce_small hf (by decide),
        reduce_small hg (by decide),
        reduce_small hh (by decide),
        reduce_small hi (by decide),
        reduce_small hk (by decide),
        reduce_small hl (by decide)]
    exact branch60 a j (reduce_large ha (by decide)) (reduce_large hj (by decide))

theorem table_complete {a b c d : Triple}
    (kept : ((blockMatrix (words a b c d)).det,red a,red b,red c,red d)
      ∈ shortList ++ longList) :
    ∃ t ∈ level4, codes (words a b c d) = codes (family4 t) := by
  rcases List.mem_append.mp kept with h|h
  · exact short_complete h
  · exact (long_rejected h (geometric a b c d).symm).elim

end Large

end WordBases
