module
public import WordBases.EdgeHole

/-! Encoding a solution by the node of its short row and the node omitted
among its long rows. Recovery uses weight and final run length. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Edge
open SequenceProofs Finset Matrix
variable {n h w d u : ℕ}

/-- The total width is n+1. -/
def profile (n h : ℕ) : Fin (n+1) → ℕ := Fin.cons h (fun _ => n)

/-- Coordinates of the pair are (light node, missing heavy node). -/
def basis (n h : ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  insert (nodeWord h p.1) (((Icc 1 (n+1)).erase p.2).image (nodeWord n))

theorem weight (b : w ∈ Icc 1 (h+1)) : wt (nodeWord h w)=h := by
  obtain ⟨pos,hi⟩ := mem_Icc.mp b
  rw [nodeWord,letter_weight]
  omega

theorem read_inj {v : ℕ} (a : w ∈ Icc 1 (h+1)) (b : v ∈ Icc 1 (h+1))
    (e : nodeWord h w=nodeWord h v) : w=v := by
  have t := congrArg Runs.trail e
  rw [nodeWord,nodeWord,letter_trail,letter_trail] at t
  have := mem_Icc.mp a
  have := mem_Icc.mp b
  omega

theorem recover_light {x p : ℕ} (lt : h<n) (a : w ∈ Icc 1 (h+1)) (b : x ∈ Icc 1 (h+1)) :
    nodeWord h x ∈ basis n h (w,p) ↔ x=w := by
  refine ⟨fun key => ?_,fun e => by rw [e];exact mem_insert_self _ _⟩
  rcases mem_insert.mp key with e|r
  · exact read_inj b a e
  obtain ⟨v,hv,ev⟩ := mem_image.mp r
  have g := congrArg wt ev
  rw [weight (mem_erase.mp hv).2,weight b] at g
  omega

theorem recover_heavy {x : ℕ} (lt : h<n) (a : w ∈ Icc 1 (h+1)) (b : x ∈ Icc 1 (n+1)) :
    nodeWord n x ∈ basis n h (w,u) ↔ x≠u := by
  refine ⟨fun key => ?_,fun ne => mem_insert_of_mem
    (mem_image_of_mem _ (mem_erase.mpr ⟨ne,b⟩))⟩
  rcases mem_insert.mp key with e|r
  · have g := congrArg wt e
    change wt (nodeWord n x) = wt (nodeWord h w) at g
    rw [weight b,weight a] at g
    omega
  obtain ⟨v,hv,ev⟩ := mem_image.mp r
  obtain ⟨ne,q⟩ := mem_erase.mp hv
  rw [← read_inj q b ev]
  exact ne

theorem basis_inj {x v : ℕ} (lt : h<n) (a : w ∈ Icc 1 (h+1)) (b : x ∈ Icc 1 (h+1))
    (c : u ∈ Icc 1 (n+1)) (eq : basis n h (w,u)=basis n h (x,v)) :
    (w,u)=(x,v) := by
  have one := (recover_light (p:=v) lt b a).mp (eq ▸ (mem_insert_self _ _ : nodeWord h w ∈ basis n h (w,u)))
  have two : u=v := by
    by_contra bad
    have r := (recover_heavy lt b c).mpr bad
    rw [← eq,recover_heavy lt a c] at r
    exact r rfl
  exact Prod.ext one two

theorem extract {x : ℕ} (small : x<2^(wt x+1)) (e : wt x=h) :
    ∃ w ∈ Icc 1 (h+1), x=nodeWord h w := by
  obtain ⟨k,le,f⟩ := small_letter small
  rw [e] at le f
  exact ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by simpa [nodeWord] using f⟩

theorem code_row {W : Fin n → ℕ} (i : Fin n) (p : w ∈ Icc 1 (h+1))
    (e : W i=nodeWord h w) (j : Fin n) :
    backwards 0 W i j=nodeRow (h,w) j.rev := by
  obtain ⟨a,b⟩ := mem_Icc.mp p
  simp only [backwards,ordinary,submatrix_apply,of_apply,id_eq,Fin.revPerm_apply,e,nodeWord]
  have g := node_row 0 h (w-1) (by omega) j.rev
  simpa only [Nat.zero_add,show w-1+1=w by omega] using g

theorem code_top {W : Fin (n+1) → ℕ} (i : Fin (n+1)) (p : w ∈ Icc 1 (n+1))
    (e : W i=nodeWord n w) (j : Fin (n+1)) :
    backwards 0 W i j=(w.choose (j.val+1):ℤ) := by
  rw [code_row i p e j]
  simp only [nodeRow,Fin.val_rev]
  rw [ite_eq_left (by omega),show n+1-(n+1-(j.val+1))=j.val+1 by omega]

end WordBases.Pieces.WindowPoly.Edge
