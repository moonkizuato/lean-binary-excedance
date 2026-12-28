module
public import WordBases.WholeDelay

/-! An offset bound independent of the number of rows. At a cut the
suffix begins at its shifted offset, even for the initial count. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly
open Finset
variable {K L n m : ℕ} {c : Fin n → ℕ}

theorem positive_count (m : ℕ) (ok : c ∈ Profiles.allowed n) : 0 < (single m c).ncard :=
  (Set.ncard_pos (single_finite (fun i => (ok.2 i).2) m)).mpr (single_nonempty m ok.2)

/-- The local hypothesis needed to pass from whole pieces to all
profiles. The extra slot hypothesis is useful for finite certificates. -/
def WholeControl (K L : ℕ) : Prop :=
  ∀ {n} (c : Fin n → ℕ), c ∈ Profiles.allowed n → Whole c → slots c ≤ K →
    (single 0 c).ncard ≤ K → ∀ m ≥ L, (single (m+1) c).ncard=(single m c).ncard

private theorem at_cut (K L n r s : ℕ) (e : r+s=n) (short : r<n ∧ s<n)
    (c : Fin n → ℕ) (ok : c ∈ Profiles.allowed n)
    (cut : ∀ i, i.val<r → c i<r) (few : (single 0 c).ncard ≤ K)
    (m : ℕ) (late : L≤m)
    (ih : ∀ l<n, ∀ d ∈ Profiles.allowed l, (single 0 d).ncard ≤ K →
      ∀ q ≥ L, (single (q+1) d).ncard=(single q d).ncard) :
    (single (m+1) c).ncard = (single m c).ncard := by
  subst n
  obtain ⟨a,oa,b,ob,rfl⟩ := split_lists ok cut
  have ha := fun i => (oa.2 i).2
  rw [single_product _ ha,zero_add] at few
  have fa := (Nat.le_mul_of_pos_right _ (positive_count r ob)).trans few
  have fb := (zero_le_offset r (fun i => (ob.2 i).2)).trans
    ((Nat.le_mul_of_pos_left _ (positive_count 0 oa)).trans few)
  rw [single_product _ ha,single_product m ha,ih _ short.1 a oa fa m late,
    show m+1+r=m+r+1 by omega,ih _ short.2 b ob fb (m+r) (by omega)]

theorem control_step_count (control : WholeControl K L) (ok : c ∈ Profiles.allowed n)
    (few : (single 0 c).ncard ≤ K) (m : ℕ) (late : L≤m) :
    (single (m+1) c).ncard = (single m c).ncard := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases g : Whole c
    · exact control c ok g ((slots_le 0 ok).trans few) few m late
    unfold Whole at g
    push Not at g
    obtain ⟨i,hi,lo⟩ := g
    refine at_cut K L n (i.val+1) (n-(i.val+1)) (by omega) (by omega) c ok ?_ few m late ?_
    · intro j le
      have := ok.1 (show j ≤ i by omega)
      omega
    intro l h d hd a q t
    exact ih l h hd a q t

theorem control_sets (control : WholeControl K L) (ok : c ∈ Profiles.allowed n)
    (few : (single 0 c).ncard ≤ K) (late : L≤m) (t : ℕ) :
    single (m+t) c = (up^[t]) '' single m c := by
  have h := fun i => (ok.2 i).2
  induction t with
  | zero => simp
  | succ t ih =>
    have step : up '' single (m+t) c = single (m+t+1) c := by
      refine Set.eq_of_subset_of_ncard_le (single_lift h _) ?_ (single_finite h _)
      rw [up_injective.injOn.ncard_image,control_step_count control ok few _ (by omega)]
    rw [← Nat.add_assoc,← step,ih,Set.image_image,Function.iterate_succ']
    rfl

theorem uniform_control (K : ℕ) : WholeControl K (delayLimit K) := by
  intro n c ok g _ f p hp
  rw [whole_step ok g f hp,up_injective.injOn.ncard_image]

/-- The list at every later offset is obtained by a common suffix.
The starting bound depends only on the initial number of solutions. -/
theorem uniform_stability (ok : c ∈ Profiles.allowed n)
    (few : (single 0 c).ncard ≤ K) (ready : delayLimit K ≤ m) (t : ℕ) :
    single (m+t) c = (up^[t]) '' single m c :=
  control_sets (uniform_control K) ok few ready t

theorem uniform_stable_count (ok : c ∈ Profiles.allowed n)
    (few : (single 0 c).ncard ≤ K) (ready : delayLimit K ≤ m) (t : ℕ) :
    (single (m+t) c).ncard = (single m c).ncard := by
  rw [uniform_stability ok few ready,(up_injective.iterate t).injOn.ncard_image]

end WordBases.Pieces.WindowPoly
