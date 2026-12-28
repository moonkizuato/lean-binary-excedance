module
public import WordBases.GapDichotomy
public import WordBases.SliceLaw
public import WordBases.Runs

/-! A putative pair of gaps 1 and 2 would add two equal-weight
sets outside the seven inherited sets. -/
@[expose] public section
namespace WordBases.Pieces
open Window Window.Head SequenceProofs RisingRows Runs Finset
variable {j s r h m n L x : ℕ}

def inherited (j L : ℕ) : Set (Finset ℕ) :=
  {S ∈ bounded j (same j) L | ∀ x∈S, j ≤ trail x}

theorem inherited_finite (j L : ℕ) : (inherited j L).Finite :=
  (bounded_finite j (same j) L).subset (fun _ h => h.1)

theorem inherited_count (j : ℕ) (room : j+8≤L) : 7≤(inherited j L).ncard := by
  induction j generalizing L with
  | zero =>
    have t : inherited 0 L=bounded 0 (same 0) L :=
      Set.Subset.antisymm (fun _ h => h.1) (fun _ h => ⟨h,fun _ _ => Nat.zero_le _⟩)
    rw [t]
    exact (seven_local 0).trans (local_mono room)
  | succ j ih =>
    obtain ⟨k,rfl⟩ : ∃ k, L=k+1 := ⟨L-1,by omega⟩
    refine (ih (L:=k) (by omega)).trans (Set.ncard_le_ncard_of_injOn up ?_
      up_injective.injOn (inherited_finite _ _))
    intro S q
    refine ⟨lift_block (b:=same j) (c:=same (j+1)) (fun _ => le_rfl)
      (fun _ => rfl) k ⟨S,q.1,rfl⟩,?_⟩
    intro a ha
    obtain ⟨w,p,rfl⟩ := mem_image.mp ha
    rw [trail_odd]
    exact Nat.succ_le_succ (q.2 _ p)

private theorem within (t d r : ℕ) (lo : 6*2^d≤r) (hi : r<7*2^d) :
    trail (stretch (d+3) r t)+2 ≤ wt r := by
  induction d generalizing r with
  | zero =>
    have e : r=6 := by norm_num at lo hi;omega
    subst r
    rw [show stretch 3 6 t=2*(4*2^t+3) by unfold stretch;ring,trail_even]
    decide +kernel
  | succ d ih =>
    rw [pow_succ] at lo hi
    let a := r/2
    have g := ih a (by unfold a;omega) (by unfold a;omega)
    rw [show d+1+3=d+3+1 by omega,stretch,pow_succ]
    rcases (show r=2*a ∨ r=2*a+1 by unfold a;omega) with e|e
    · rw [e,wt_even,show 2^(d+3)*2*2^t+2*a=2*(stretch (d+3) a t) by unfold stretch;ring,
        trail_even]
      omega
    · rw [e,wt_odd,show 2^(d+3)*2*2^t+(2*a+1)=2*(stretch (d+3) a t)+1 by
          unfold stretch;ring,trail_odd]
      omega

theorem early_break (p : Prefix110 s r) (w : wt r+1=j+2) (t : ℕ) :
    trail (stretch s r t)<j := by
  obtain ⟨d,rfl,a,b⟩ := p
  have := within t d r a b
  omega

def trio (x m n : ℕ) : Finset ℕ := {x,m,n}

theorem trio_mem (wx : wt x=j+2) (wm : wt m=j+2) (wn : wt n=j+2)
    (d : minor (j+2) x m n ^2=1) (hx : x<L) (hm : m<L) (hn : n<L) :
    trio x m n ∈ bounded j (same j) L := by
  refine ⟨⟨![x,m,n],?_,?_,?_⟩,?_⟩
  · rw [oriented,neg_sq];exact d
  · intro i
    fin_cases i <;> simp [same,wx,wm,wn]
  · ext y
    simp [trio,codes,Fin.exists_fin_succ,eq_comm]
  intro a ha
  have : a<L := by simp [trio] at ha; omega
  exact this.trans Nat.lt_two_pow_self

theorem different {y : ℕ} (ne : x≠y) (d : minor h x m n ^2=1) :
    trio x m n≠trio y m n := by
  intro eq
  have p : x∈trio y m n := eq ▸ (show x∈trio x m n by simp [trio])
  simp only [trio,mem_insert,mem_singleton] at p
  rcases p with e|rfl|rfl
  · contradiction
  all_goals
    unfold minor vol Window.pos Window.neg at d
    push_cast at d
    ring_nf at d
    contradiction

end WordBases.Pieces
