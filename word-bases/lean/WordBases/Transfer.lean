module
public import WordBases.Census

/-! Transfer from the finite table to arbitrary, unbounded zero runs. -/
@[expose] public section
namespace WordBases
namespace Large

open Sieve
variable {a b c d : Triple}

private theorem init_mem (w : Triple) : support w ∈ initial := by
  have hf (x : ℕ) : flag x ∈ [0,1] := by unfold flag; split <;> simp
  exact List.mem_flatMap.mpr ⟨_,hf w.1,List.mem_flatMap.mpr
    ⟨_,hf w.2.1,List.mem_map.mpr ⟨_,hf w.2.2,rfl⟩⟩⟩

private theorem init_box (w : Triple) : wordBox 1 1 (support w) w := by
  have hf (x : ℕ) : Covers 1 1 (flag x) x := by
    unfold flag
    split
    · exact Or.inl (by omega)
    · exact Or.inr ⟨le_rfl,x-1,by omega⟩
  exact ⟨hf _,hf _,hf _⟩

theorem begin_census (hab : key (support a) ≤ key (support b))
    (hbc : key (support b) ≤ key (support c))
    (hcd : key (support c) ≤ key (support d)) (hu : det4 a b c d ^ 2 = 1) :
    represented 1 1 s1 a b c d := by
  have hs : det4 a b c d ∈ [1,-1] := by
    rw [sq,Int.mul_eq_one_iff_eq_one_or_neg_one] at hu
    simpa only [List.mem_cons,List.not_mem_nil,or_false,and_self] using hu
  refine ⟨_,_,_,_,?_,init_box a,init_box b,init_box c,init_box d⟩
  refine List.mem_flatMap.mpr ⟨_,hs,List.mem_flatMap.mpr ⟨_,init_mem a,
    List.mem_flatMap.mpr ⟨_,init_mem b,List.mem_flatMap.mpr ⟨_,init_mem c,
    List.mem_filterMap.mpr ⟨_,init_mem d,?_⟩⟩⟩⟩⟩
  have pass := survives (by decide +kernel : periodic 2 1 1)
    (init_box a) (init_box b) (init_box c) (init_box d)
  simp only [hab,hbc,hcd,pass,and_self,ite_true]

theorem run_census (start : represented 1 1 s1 a b c d) :
    represented 9 51840 s51840 a b c d := by
  have step2 : represented 3 2 s2 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) start
  have step4 : represented 4 4 s4 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step2
  have step12 : represented 4 12 s12 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step4
  have step36 : represented 4 36 s36 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step12
  have step144 : represented 6 144 s144 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step36
  have step288 : represented 7 288 s288 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step144
  have step1440 : represented 7 1440 s1440 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step288
  have step4320 : represented 7 4320 s4320 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step1440
  have step8640 : represented 8 8640 s8640 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step4320
  have step25920 : represented 8 25920 s25920 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step8640
  have step51840 : represented 9 51840 s51840 a b c d :=
    next_stage (by decide) (by decide) (by decide +kernel) step25920
  exact step51840

private theorem reduce_same {r x : ℕ} (h : Covers 9 51840 r x) : reduce x = reduce r := by
  rcases h with rfl|⟨hr,t,rfl⟩
  · rfl
  unfold reduce
  rw [ite_eq_right (by omega),ite_eq_right (by omega),
     show r+51840*t-9=r-9+51840*t by omega,Nat.add_mul_mod_self_left]

private theorem red_same {r x : Triple} (box : wordBox 9 51840 r x) : red x = red r :=
  Prod.ext (reduce_same box.1) (Prod.ext (reduce_same box.2.1) (reduce_same box.2.2))

private theorem canonical :
    ∀ r ∈ shortList ++ longList, red r.2.1 = r.2.1 ∧ red r.2.2.1 = r.2.2.1 ∧
      red r.2.2.2.1 = r.2.2.2.1 ∧ red r.2.2.2.2 = r.2.2.2.2 := by
  decide +kernel

theorem finish_census (checked : finiteCheck = true) (start : represented 1 1 s1 a b c d) :
    ∃ t ∈ level4, codes (words a b c d) = codes (family4 t) := by
  obtain ⟨u,v,w,x,mem,hu,hv,hw,hx⟩ := run_census start
  have kept : (det4 a b c d,u,v,w,x) ∈ shortList ++ longList :=
    List.contains_iff_mem.mp (List.all_eq_true.mp checked _ mem)
  obtain ⟨u',v',w',x'⟩ := canonical _ kept
  change red u = u at u'
  change red v = v at v'
  change red w = w at w'
  change red x = x at x'
  apply table_complete
  rwa [geometric,red_same hu,red_same hv,red_same hw,red_same hx,u',v',w',x']

end Large
end WordBases
