module
public import WordBases.SpareRigidity

/-! For every width and every offset, the complete unordered list for one
lighter row is obtained by appending a common string of ones. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

variable {m : ℕ} {y : Fin n → ℕ}

theorem push_node (m : ℕ) (hi : w≤h+1) :
    nodeWord (m+1+h) w=2*nodeWord (m+h) w+1 := by
  rw [nodeWord,nodeWord,letter,letter,show m+1+h-(w-1)=m+h-(w-1)+1 by omega,
    RisingRows.appendOnes,RisingRows.appendOnes,pow_succ',mul_assoc]
  have e : 0<2^(m+h-(w-1))*(2*(2^(w-1)-1)+1) := by positivity
  omega

theorem push_basis (hy : Omit y u) (m : ℕ) (hi : w≤h+1) :
    (up^[m]) (basis n h (w,u)) = insert (nodeWord (m+h) w)
      (univ.image (fun i => nodeWord (m+n) (y i))) := by
  induction m with
  | zero =>
    simp only [Function.iterate_zero_apply,basis,← hy.image,image_image,
      Function.comp_def,zero_add]
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,up,image_insert,image_image,push_node m hi]
    congr 2
    funext i
    exact (push_node m (mem_Icc.mp (mem_erase.mp (hy.rest i)).2).2).symm

theorem no_new (lt : h<n) (m : ℕ) :
    single m (profile n h) ⊆ (up^[m]) '' single 0 (profile n h) := by
  rintro S ⟨⟨W,d,w,rfl⟩,sm⟩
  have top (i) : wt (W i)<m+(n+1) := by
    rw [w,raised]
    cases i using Fin.cases <;> simp only [profile,Fin.cons_zero,Fin.cons_succ] <;> omega
  obtain ⟨l,pl,_,el,vl⟩ := node_data d top sm 0 h (by simp [w,raised,profile])
  have left (j) : backwards m W 0 j=nodeRow (h,l) j.rev := by
    simp only [backwards,submatrix_apply,id_eq,Fin.revPerm_apply,vl]
  have get (i : Fin n) : ∃ z : ℕ, 0<z ∧ W i.succ=nodeWord (m+n) z ∧
      ∀ j, backwards m W i.succ j=(z.choose (j.val+1):ℤ) := by
    obtain ⟨k,e,r⟩ := high_node (m:=m) i.succ (by simp [w,raised,profile])
      (sm _ (mem_image_of_mem W (mem_univ i.succ)))
    exact ⟨k+1,Nat.succ_pos _,e,r⟩
  choose y py ey vy using get
  have unit := abs_unit (backwards_unit d top)
  have rows : Spare.Rows (backwards m W) y := vy
  obtain ⟨u,hy⟩ := find_omission (rows.injective unit)
    (fun i => mem_Icc.mpr ⟨py i,rows.rigidity unit py i⟩)
  have hi := hy.light_bound _ lt left vy unit
  have pu := mem_Icc.mp hy.mem
  have b := hy.score_det _ (show h+(n-h)=n by omega) hi left vy
  have p : 0<n-h := by omega
  have hit := (score_iff p pl pu.1).mp (b.symm.trans unit)
  refine ⟨basis n h (l,u),realize p (by omega) (mem_Icc.mpr ⟨pl,hi⟩) hy.mem hit,?_⟩
  rw [push_basis hy m hi,codes_front,el,show (fun i : Fin n => W i.succ)=
    (fun i => nodeWord (m+n) (y i)) from funext ey]
  rfl

theorem all_offsets (lt : h<n) (m : ℕ) :
    single m (profile n h)=(up^[m]) '' single 0 (profile n h) := by
  apply Set.Subset.antisymm (no_new lt m)
  have bound (i) : profile n h i<n+1 := by
    cases i using Fin.cases <;> simp only [profile,Fin.cons_zero,Fin.cons_succ] <;> omega
  induction m with
  | zero => simp
  | succ m ih =>
    have p := (Set.image_mono ih).trans (single_lift bound m)
    rw [Set.image_image] at p
    rw [Function.iterate_succ']
    exact p

theorem full_list (lt : h<n) (m : ℕ) :
    single m (profile n h)=(up^[m]) '' ↑((pairs h (n-h)).image (basis n h)) := by
  rw [all_offsets lt,solution_list (show 0<n-h by omega) (show h+(n-h)=n by omega)]

theorem count (lt : h<n) (m : ℕ) :
    (single m (profile n h)).ncard=h+1+2*(2*(h+1)-(n+1)) := by
  rw [all_offsets lt,(up_injective.iterate m).injOn.ncard_image,initial lt]

end WordBases.Pieces.WindowPoly.Edge
