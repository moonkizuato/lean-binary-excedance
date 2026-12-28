module
public import WordBases.WeightTwo

/-! The upper bounds as explicit lists of unordered sets, valid even at
offsets where additional node labels become available. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Finset
variable {n m : ℕ}

/-- A piece of length n+3 with one light row. -/
def monoProfile (n : ℕ) : Fin (n+3) → ℕ := Fin.cons 2 (fun _ => n+2)

/-- A piece of length n+3 with two light rows. -/
def doubleProfile (n : ℕ) : Fin (n+3) → ℕ := Fin.cons 2 (Fin.cons 2 (fun _ => n+2))

theorem mono_bounds (n : ℕ) (i : Fin (n+3)) :
    i.val≤monoProfile n i ∧ monoProfile n i<n+3 := by
  cases i using Fin.cases <;> simp only [monoProfile,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,
    Fin.val_succ] <;> omega

theorem double_bounds (n : ℕ) (i : Fin (n+3)) :
    i.val≤doubleProfile n i ∧ doubleProfile n i<n+3 := by
  cases i using Fin.cases with
  | zero => simp only [doubleProfile,Fin.cons_zero,Fin.val_zero];omega
  | succ i =>
    cases i using Fin.cases <;>
      simp only [doubleProfile,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ] <;> omega

def monoSet (m n w : ℕ) : Finset ℕ :=
  insert (nodeWord (m+2) w) (highSet (n+5) (m+(n+5)) (n+3+w) (n+7))

def doubleSet (m n u v : ℕ) : Finset ℕ :=
  insert (nodeWord (m+2) u)
    (insert (nodeWord (m+2) v) (highSet (n+4) (m+(n+5)) (n+3+u) (n+3+v)))

theorem mono_candidates (m n : ℕ) :
    single m (monoProfile (n+3)) ⊆
      {monoSet m n 1,monoSet m n 2,monoSet m n 3} := by
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  have top (i) : wt (W i)<m+(n+6) := by
    rw [w,raised];exact Nat.add_lt_add_left (mono_bounds _ i).2 _
  have sm (i) := p (W i) (mem_image_of_mem W (mem_univ i))
  obtain ⟨u,hu,e,f⟩ := low_node d top 0 (by rw [w,raised,monoProfile,Fin.cons_zero]) (sm 0)
  have high (i : Fin (n+5)) := high_node (m:=m) i.succ
    (W:=W) (by rw [w,raised,monoProfile,Fin.cons_succ]) (sm i.succ)
  choose k form row using high
  obtain ⟨a,b,h,match1⟩ := mono_complete k (backwards m W) (backwards_unit d top) hu f row
  have eq : codes (fun i => W i.succ)=highSet (n+5) (m+(n+5)) a b := by
    rw [show (fun i => W i.succ)=(fun i => nodeWord (m+(n+5)) (k i+1)) from funext form]
    exact h.high _
  rw [codes_front W,eq,e,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases match1 with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem double_candidates (m n : ℕ) :
    single m (doubleProfile (n+3)) ⊆
      {doubleSet m n 1 2,doubleSet m n 1 3,doubleSet m n 2 3} := by
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  have top (i) : wt (W i)<m+(n+6) := by
    rw [w,raised];exact Nat.add_lt_add_left (double_bounds _ i).2 _
  have sm (i) := p (W i) (mem_image_of_mem W (mem_univ i))
  obtain ⟨u,hu,e,f⟩ := low_node d top 0 (by rw [w,raised,doubleProfile,Fin.cons_zero]) (sm 0)
  obtain ⟨v,hv,r,s⟩ := low_node d top (Fin.succ 0)
    (by rw [w,raised,doubleProfile,Fin.cons_succ,Fin.cons_zero]) (sm _)
  have high (i : Fin (n+4)) := high_node (m:=m) i.succ.succ
    (W:=W) (by rw [w,raised,doubleProfile,Fin.cons_succ,Fin.cons_succ]) (sm _)
  choose k form row using high
  obtain ⟨a,b,h,t⟩ := double_complete k (backwards m W) (backwards_unit d top) hu hv f s row
  have eq : codes (fun i => W i.succ.succ)=highSet (n+4) (m+(n+5)) a b := by
    rw [show (fun i => W i.succ.succ)=(fun i => nodeWord (m+(n+5)) (k i+1)) from funext form]
    exact h.high _
  rw [codes_front W,codes_front (fun i => W i.succ),eq,e,r,
    Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases t with t|t
  · rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rw [insert_comm]
  rcases t with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

end WordBases.Pieces.WindowPoly
