module
public import WordBases.OddBounds

/-! Soundness of the reverse walk. Failure to prove a strict
separation requires checking the seed and every legal final zero. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

namespace FilterOdd
variable {k d : ℕ} {v f g p : Row} {m t : ℤ}

private theorem clash {a b : ℤ} (lt : |b| < m*a) (size : |m|≤|t|) (e : t*a=b) : False := by
  rw [← e,abs_mul] at lt
  have h := le_abs_self (m*a)
  rw [abs_mul] at h
  exact (not_lt.mpr (h.trans (mul_le_mul_of_nonneg_right size (abs_nonneg a)))) lt

private theorem clash_pair (l : 0 < dot v (branch m f g))
    (r : 0 < dot v (diff (scaleRow m f) g))
    (size : |m| ≤ |t|) (e : t*dot v f=dot v g) : False := by
  refine clash (a:=dot v f) (b:=dot v g) ?_ size e
  simp only [branch,plus,diff,scaleRow,dot] at l r ⊢
  rw [abs_lt]
  constructor <;> linarith only [l,r]

private theorem strict_sound (h : strict k m f g=true) (b : Box k v)
    (size : |m| ≤ |t|) (e : t*dot v f=dot v g) : False := by
  simp only [strict,Bool.and_eq_true,decide_eq_true_eq] at h
  exact clash_pair (b.positive h.1) (b.positive h.2) size e

private theorem seed_sound (h : seedTest m f g=true)
    (size : |m| ≤ |t|) (e : t*dot (3,3,1) f=dot (3,3,1) g) : False := by
  simp only [seedTest,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · rw [← e,abs_mul] at h
    exact (not_lt.mpr (mul_le_mul_of_nonneg_right
      ((le_abs_self m).trans size) (abs_nonneg _))) h
  · exact h (Int.emod_eq_zero_of_dvd ⟨t,by rw [← e,mul_comm]⟩)

theorem walk_sound (h : walk m d k f g=true) (path : OddPath k v)
    (size : |m| ≤ |t|) (e : t*dot v f=dot v g) : False := by
  induction d generalizing k f g v with
  | zero => simp [walk] at h
  | succ d ih =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with a|⟨test,all⟩
    · have b := box_of_path path
      simp only [stop,Bool.or_eq_true] at a
      rcases a with s|s
      · exact strict_sound s b size e
      exact strict_sound s b (by rw [abs_neg]; exact size) e
    cases path with
    | start _ => exact seed_sound test size e
    | @step l i r ok le old =>
      have mem : i ∈ steps k := by
        simp only [steps,List.mem_filter,List.mem_range,decide_eq_true_eq]
        exact ⟨Nat.lt_succ_of_le le,old.two,ok⟩
      have next := List.all_eq_true.mp all i mem
      exact ih next old (by rw [pull_eq,pull_eq]; exact e)

private theorem high_sound (h : high p=true) (hk : 65≤k) (b : Box k v) :
    0 < dot (gap k v) p := by
  simp only [high,decide_eq_true_eq] at h
  obtain ⟨c,y,x⟩ := h
  have a : 0 ≤ 2*p.2.1+((k:ℤ)-1)*p.2.2 := by
    linarith only [y,mul_nonneg (show (0:ℤ)≤k-65 by omega) c.le]
  have s : 0 ≤ 3*p.2.1+((k:ℤ)+64)*p.2.2 := by
    linarith only [y,mul_nonneg (show (0:ℤ)≤k-32 by omega) c.le]
  have f : 0 < 6*p.1+3*(k:ℤ)*p.2.1+(k:ℤ)*(k-1:ℤ)*p.2.2 := by
    linarith only [x,mul_nonneg (show (0:ℤ)≤k-65 by omega) s]
  have b1 : 0 < (pull k p).1 := by
    have e := twice (k+1)
    push_cast at e
    simp only [pull]
    linarith only [mul_pos (show (0:ℤ)<k+1 by omega) f,
      congrArg (fun z : ℤ => z*p.2.1) e,
      congrArg (fun z : ℤ => z*p.2.2) (common k),
      congrArg (fun z : ℤ => z*((k:ℤ)+1)*p.2.2) (twice k)]
  have b2 : 0 ≤ (pull k p).2.1 := by
    simp only [pull]
    linarith only [mul_nonneg (Int.natCast_nonneg k) a,
      congrArg (fun z : ℤ => z*p.2.2) (twice k)]
  have b3 : 0 ≤ (pull k p).2.2 := mul_nonneg (by omega) c.le
  rw [← pull_eq]
  have t := b.pos
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (by omega : 0<v.1) b1)
      (mul_nonneg ((show 0≤v.1 by omega).trans b.mid) b2))
    (mul_nonneg b.last b3)

theorem strong_sound (x w : Row) (a : strong m x w=true) (path : OddPath k v)
    (size : |m| ≤ |t|) (e : t*dot v (forms x w).1=dot v (forms x w).2) : False := by
  simp only [strong,Bool.and_eq_true] at a
  rcases a with ⟨⟨l,r⟩,tree⟩
  cases path with
  | start _ => exact walk_sound tree (.start (by decide)) size e
  | @step cap i s ok le before =>
    by_cases small : i≤64
    · exact walk_sound tree (.step ok small before) size e
    have big : 65 ≤ i := by omega
    have box := box_of_path before
    exact clash_pair (high_sound l big box) (high_sound r big box) size e

end FilterOdd

end WordBases.Window.Head
