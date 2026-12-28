module
public import WordBases.TwinLabels

/-! The two exceptional solutions at every width at least four, and
at every offset. No enumeration in the width or offset is used. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open SequenceProofs Finset
variable {n m : ℕ}

def matched (m a : ℕ) (k : Fin (n+1) → ℕ) :=
  insert (letter a (m+1-a)) (codes (fun i => letter (k i) (m+(n+1)-k i)))

private theorem match_codes {W : Fin (n+2) → ℕ} {a : ℕ} {k : Fin (n+1) → ℕ}
    (σ : Equiv.Perm (Fin (n+1))) (h : W 0=letter a (m+1-a))
    (q : ∀ i, W i.succ=letter (k i) (m+(n+1)-k i)) :
    codes W=matched m a (k ∘ σ) := by
  let Y (i : Fin (n+1)) := W i.succ
  have g : codes W=insert (W 0) (codes Y) := by
    ext x
    simp only [codes,mem_insert,mem_image,mem_univ,true_and,Fin.exists_fin_succ]
    simp [Y,eq_comm]
  rw [g,h,← Large.codes_permuted Y σ]
  have r : Y ∘ σ = fun i => letter ((k ∘ σ) i) (m+(n+1)-(k ∘ σ) i) :=
    funext fun i => q (σ i)
  rw [r]
  rfl

theorem twin_candidates (m : ℕ) (big : 2≤n) :
    single m (twinProfile n) ⊆
      {matched m 0 (lastRaised (n+1)),matched m 1 (fun i : Fin (n+1) => i.val)} := by
  rintro _ ⟨⟨W,d,w,rfl⟩,p⟩
  obtain ⟨a,k,σ,h,q,t⟩ := twin_labels big d w
    (fun i => p (W i) (mem_image_of_mem W (mem_univ i)))
  rw [match_codes σ h q,Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases t with ⟨rfl,e⟩|⟨rfl,e⟩
  · left;rw [e]
  right
  rw [show k ∘ σ=(fun i => i.val) from funext e]

theorem two_lower {c : Fin n → ℕ} (m : ℕ)
    (ok : ∀ i, i.val≤c i ∧ c i<n) (f : ¬Flat c) : 2 ≤ (single m c).ncard := by
  have p := (Set.ncard_pos (single_finite (fun i => (ok i).2) m)).mpr (single_nonempty m ok)
  have h := mt (single_unique_iff m ok).mp f
  omega

private theorem card_pair (S T : Finset ℕ) : ({S,T} : Set (Finset ℕ)).ncard ≤ 2 := by
  by_cases e : S=T
  · rw [e,Set.pair_eq_singleton,Set.ncard_singleton];decide
  exact (Set.ncard_pair e).le

theorem twin_count (m : ℕ) (big : 2≤n) : (single m (twinProfile n)).ncard=2 := by
  apply le_antisymm _ (two_lower m (twin_bounds n) (twin_not_flat n (by omega)))
  exact (Set.ncard_le_ncard (twin_candidates m big)).trans (card_pair _ _)

theorem twin_list (m : ℕ) (big : 2≤n) :
    single m (twinProfile n) =
      {matched m 0 (lastRaised (n+1)),matched m 1 (fun i : Fin (n+1) => i.val)} := by
  apply Set.eq_of_subset_of_ncard_le (twin_candidates m big)
  rw [twin_count m big]
  exact card_pair _ _

end WordBases.Pieces.WindowPoly
