module
public import WordBases.CutProduct
public import WordBases.Density
public import WordBases.Sizes

/-! Two mathematical finiteness inputs from the paper suffice for the
short-piece count. They are explicit hypotheses here. Neither census
program is used. -/
@[expose] public section
namespace WordBases.Pieces
open Profiles Multiplicity

/-- Both shapes of a three-row piece ending at the index j+2.
The first four positions are taken care of by the small arity results. -/
def TripleInput : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    (block j (fun _ : Fin 3 => j+2)).Finite ∧
    (block j (fun i : Fin 3 => if i.val=0 then j+1 else j+2)).Finite

private theorem finite_sub {m : ℕ} (b : Fin m → ℕ) (f : (bases m).Finite) :
    (fiber b).Finite := by
  refine f.subset ?_
  rintro S ⟨X,u,_,rfl⟩
  exact ⟨X,u,rfl⟩

private theorem small_finite {m : ℕ} {b : Fin m → ℕ} (ok : b ∈ allowed m)
    (small : m ≤ 3) : (fiber b).Finite := by
  have f := Set.finite_of_ncard_ne_zero (show (bases 3).ncard ≠ 0 by rw [all_three]; decide)
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
  · have t := extend_allowed ok (n:=1) le_rfl
    have q := (finite_sub (extend (extend b 1) 2) f).encard_lt_top
    rw [extend_count t (.inr rfl),extend_count ok (.inl rfl)] at q
    exact Set.encard_lt_top_iff.mp q
  · have q := (finite_sub (extend b 2) f).encard_lt_top
    rw [extend_count ok (.inr rfl)] at q
    exact Set.encard_lt_top_iff.mp q
  · have q := (finite_sub (extend b 1) f).encard_lt_top
    rw [extend_count ok (.inl rfl)] at q
    exact Set.encard_lt_top_iff.mp q
  · exact finite_sub b f

/-- The analytical part of the paper supplies the first two premises. -/
theorem Short.finite_fiber (four : (bases 4).Finite) (three : TripleInput)
    {m : ℕ} {b : Fin m → ℕ} (h : Short b) : (fiber b).Finite := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : m≤3
    · exact small_finite h.1 small
    by_cases eq : m=4
    · subst m; exact finite_sub b four
    obtain ⟨n,rfl⟩ : ∃ n, m=n+5 := ⟨m-5,by omega⟩
    rcases h.cases_last with ⟨a,p,rfl⟩|⟨a,p,rfl⟩|⟨a,p,rfl⟩|⟨a,p,rfl⟩
    · rw [← Set.encard_lt_top_iff,extend_count p.1 (.inl rfl)]
      exact (ih _ (by omega) p).encard_lt_top
    · rw [← Set.encard_lt_top_iff,extend_count p.1 (.inr rfl)]
      exact (ih _ (by omega) p).encard_lt_top
    · exact cut_finite (fun i => (p.1.2 i).2) (fun _ => by omega)
        (ih _ (by omega) p) (three (n+2) (by omega)).1
    · exact cut_finite (fun i => (p.1.2 i).2) (fun _ => by split <;> omega)
        (ih _ (by omega) p) (three (n+2) (by omega)).2

theorem lower_bound (four : (bases 4).Finite) (three : TripleInput)
    {m : ℕ} (hm : 2 ≤ m) :
    3*2^(m-2) + (if m%3=1 then 3 else 0) ≤ (Rays.exceptions m).ncard + 1 := by
  have finite_allowed : (allowed m).Finite := by
    apply Set.finite_coe_iff.mp
    exact Finite.of_injective
      (fun b : Profile m => fun i : Fin m => (⟨b.val i,(b.property.2 i).2⟩:Fin m))
      (fun _ _ eq => Subtype.ext (funext fun i => congrArg (@Fin.val m) (congrFun eq i)))
  have f : (Rays.exceptions m).Finite := finite_allowed.subset (fun _ h => h.1)
  have sub : covered m ⊆ Rays.exceptions m :=
    fun _ h => ⟨h.1, Short.finite_fiber four three h⟩
  rw [← closed_at hm]
  exact Nat.add_le_add_right (Set.ncard_le_ncard sub f) _

end WordBases.Pieces
