module
public import WordBases.GrowingFamily

/-! Isolate precisely the whole-piece statement used by the separate
computation. All converse results in this file take it as a premise. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {n : ℕ} {c : Fin n → ℕ}

def IsSeed (c : Fin n → ℕ) : Prop :=
  ∃ e : n=8, c = fun i => Eight.profile (i.cast e)

/-- No external result is imported as an axiom. -/
def SmallPieces : Prop :=
  ∀ {n} (c : Fin n → ℕ), c ∈ Profiles.allowed n → Whole c → slots c ≤ 8 →
    (single 0 c).ncard ≤ 8 →
    (∀ m, (single m c).ncard=(single 0 c).ncard) ∨ IsSeed c

theorem seven_if (cert : SmallPieces) : WholeControl 7 0 := by
  intro n c ok g lt low m _
  rcases cert c ok g (by omega) (by omega) with h|⟨e,rfl⟩
  · rw [h,h m]
  subst n
  have t : (single 0 Eight.profile).ncard ≤ 7 := low
  rw [Eight.exactly_eight] at t
  omega

theorem eight_if (cert : SmallPieces) : WholeControl 8 1 := by
  intro n c ok g lt low m pos
  rcases cert c ok g lt low with h|⟨e,rfl⟩
  · rw [h,h m]
  subst n
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' pos
  exact (Nine.exactly_nine (t+1)).trans (Nine.exactly_nine t).symm

theorem sharp_if_small (cert : SmallPieces) : IsGreatest {k | ArrivalFloor k} 8 :=
  sharp_if_seven (seven_if cert)

def HasShape (c : Fin n → ℕ) : Prop :=
  ∃ (s : ℕ) (e : n=8+s) (d : Fin (8+s) → ℕ), d ∈ extensions s ∧ c = fun i => d (i.cast e)

private theorem shape_at (cert : SmallPieces) (r s : ℕ) (size : r+1+s=n)
    (h : c ∈ growing n) (first : FirstCut c r) : HasShape c := by
  subst n
  obtain ⟨ok,few,m,grow⟩ := h
  have cut (i : Fin (r+1+s)) (le : i.val<r+1) : c i<r+1 := by
    let j : Fin (r+1+s) := ⟨r,by omega⟩
    have u := first.1 j rfl
    have w := ok.1 (show i ≤ j from Fin.le_def.mpr (by change i.val≤r;omega))
    omega
  obtain ⟨a,oa,b,ob,rfl⟩ := split_lists ok cut
  have ha := fun i => (oa.2 i).2
  rw [single_product _ ha,zero_add] at few
  rw [single_product _ ha,single_product m ha,zero_add] at grow
  have fa := (Nat.le_mul_of_pos_right _ (positive_count (r+1) ob)).trans few
  have fb := (zero_le_offset (r+1) (fun i => (ob.2 i).2)).trans
    ((Nat.le_mul_of_pos_left _ (positive_count 0 oa)).trans few)
  rcases cert a oa ((first_join oa).mp first) ((slots_le 0 oa).trans fa) fa with flat|⟨e,h⟩
  · have stable := control_sets (eight_if cert) ob fb (show 1≤r+1 by omega) m
    rw [flat m,Nat.add_comm m,stable,(up_injective.iterate m).injOn.ncard_image] at grow
    exact (lt_irrefl _ grow).elim
  have sr : r=7 := by omega
  subst r
  have eq : a=Eight.profile := h
  rw [eq] at few ⊢
  rw [Eight.exactly_eight] at few
  have pos := positive_count (7+1) ob
  have tail : b ∈ uniqueLists 0 s := by
    rw [uniqueLists,Profiles.actual_eq]
    exact ⟨ob,(single_unique_all (7+1) 0 ob.2).mp (by omega)⟩
  exact ⟨s,rfl,joinLists Eight.profile b,⟨b,tail,rfl⟩,rfl⟩

theorem growing_iff (cert : SmallPieces) : c ∈ growing n ↔ HasShape c := by
  constructor
  · intro h
    cases n with
    | zero =>
      have f : Flat c := fun i => Fin.elim0 i
      obtain ⟨ok,_,m,g⟩ := h
      rw [(single_unique_iff m ok.2).mpr f,(single_unique_iff 0 ok.2).mpr f] at g
      omega
    | succ n =>
      obtain ⟨i,first⟩ := first_cut_exists h.1
      exact shape_at cert i.val (n-i.val) (by omega) h first
  rintro ⟨s,e,d,h,rfl⟩
  subst n
  exact extensions_grow s h

theorem growing_count (cert : SmallPieces) (s : ℕ) : (growing (8+s)).ncard=2^(s-1) := by
  have e : growing (8+s)=extensions s := by
    refine Set.Subset.antisymm ?_ (extensions_grow s)
    intro d hd
    obtain ⟨t,size,f,h,rfl⟩ := (growing_iff cert).mp hd
    have eq := Nat.add_left_cancel size
    subst t
    exact h
  rw [e,extension_card]

theorem gain_profile (cert : SmallPieces) (h : c ∈ growing n) :
    (single 0 c).ncard=8 ∧ ∀ m, (single (m+1) c).ncard=9 := by
  obtain ⟨s,e,d,hd,rfl⟩ := (growing_iff cert).mp h
  subst n
  exact (extension_counts hd).2

theorem width_floor (cert : SmallPieces) (h : c ∈ growing n) : 8 ≤ n := by
  obtain ⟨s,e,_⟩ := (growing_iff cert).mp h
  omega

theorem eight_loss (cert : SmallPieces) (m n : ℕ) :
    (exactLists 8 0 n).ncard = (exactLists 8 (m+1) n).ncard + (growing n).ncard := by
  have e : exactLists 8 0 n = exactLists 8 (m+1) n ∪ growing n := by
    ext d
    constructor
    · rintro ⟨ok,h⟩
      have le := zero_le_offset (m+1) (fun i => (ok.2 i).2)
      rcases le.eq_or_lt with u|u
      · exact .inl ⟨ok,u.symm.trans h⟩
      exact .inr ⟨ok,h.le,_,u⟩
    rintro (⟨ok,h⟩|h)
    · have le := zero_le_offset (m+1) (fun i => (ok.2 i).2)
      rcases le.eq_or_lt with u|u
      · exact ⟨ok,u.trans h⟩
      have hd : d ∈ growing n := ⟨ok,le.trans h.le,_,u⟩
      exact ⟨ok,(gain_profile cert hd).1⟩
    exact ⟨h.1,(gain_profile cert h).1⟩
  have g : Disjoint (exactLists 8 (m+1) n) (growing n) := by
    rw [Set.disjoint_left]
    rintro d ⟨_,h⟩ t
    rw [(gain_profile cert t).2 m] at h
    omega
  rw [e,Set.ncard_union_eq g (exact_finite _ _ _)
    ((allowed_finite _).subset fun _ h => h.1)]

theorem eight_loss_formula (cert : SmallPieces) (m s : ℕ) :
    (exactLists 8 0 (8+s)).ncard = (exactLists 8 (m+1) (8+s)).ncard + 2^(s-1) := by
  rw [eight_loss cert m,growing_count cert]

end WordBases.Pieces.WindowPoly
