module
public import WordBases.Insertion

/-! Last three block counts, in decreasing column order. A zero at height h
acts diagonally. Modulo 30 each of its positive powers reduces to one of
the first four positive powers. Lists retain duplicates for a short proof. -/
@[expose] public section
namespace WordBases
namespace Window
open SequenceProofs RisingRows
abbrev V := ℕ × ℕ × ℕ
def step (h : ℕ) (v : V) : V :=
  (v.1,(h*v.1 + v.2.1)%30,((h-1)*v.2.1 + v.2.2)%30)
def scale (h : ℕ) (v : V) : V :=
  (((h+1)*v.1)%30,(h*v.2.1)%30,((h-1)*v.2.2)%30)
def live (v : V) : Bool :=
  Nat.gcd 30 (Nat.gcd v.1 (Nat.gcd v.2.1 v.2.2)) == 1
def steps {α : Type} (f : α → α) (x : α) :=
  [x, f x, f (f x), f (f (f x)), f (f (f (f x)))]
def high : ℕ → List V
  | 0 => [(1,0,0)]
  | k+1 => ((high k).flatMap fun x => steps (scale (k+1)) (step (k+1) x)).filter live
def pairs : ℕ → List (V × V)
  | 0 => [((0,1,0),(1,1,0))]
  | k+1 => ((pairs k).flatMap fun x =>
      steps (Prod.map (scale (k+2)) (scale (k+2))) (Prod.map (step (k+2)) (step (k+2)) x)).filter fun p => live p.1 && live p.2

def rowAt (h n : ℕ) : V := (B n (h+1), B n h, B n (h-1))
def red (m : ℕ) (v : V) : V := (v.1 % m, v.2.1 % m, v.2.2 % m)
def state (h n : ℕ) := red 30 (rowAt h n)

private theorem addMod (a b c : ℕ) :
    (a * (b % 30) + c % 30) % 30 = (a*b+c)%30 := by
  rw [Nat.add_mod_mod,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]

theorem state_one {h n : ℕ} (small : wt n ≤ h) :
    state (h+1) (2*n+1) = step (h+1) (state h n) := by
  simp only [state,red,rowAt,step,B_odd,B_above (show wt n+1<h+1+1 by omega),
    Nat.add_sub_cancel,mul_zero,zero_add,addMod]

theorem state_zero (h n : ℕ) : state h (2*n) = scale h (state h n) := by
  simp only [state,red,rowAt,scale,B_even,Nat.mul_mod_mod]

theorem gcdTest (v : V) :
    live v = true ↔
      ∀ d : ℕ, d ∣ 30 → d ∣ v.1 → d ∣ v.2.1 → d ∣ v.2.2 → d=1 := by
  simp only [live,beq_iff_eq]
  constructor
  · intro eq d a b c e
    exact Nat.eq_one_of_dvd_one (eq ▸ Nat.dvd_gcd a (Nat.dvd_gcd b (Nat.dvd_gcd c e)))
  · intro h
    have self : Nat.gcd 30 (Nat.gcd v.1 (Nat.gcd v.2.1 v.2.2)) ∣
        Nat.gcd 30 (Nat.gcd v.1 (Nat.gcd v.2.1 v.2.2)) := dvd_refl _
    simp only [Nat.dvd_gcd_iff] at self
    exact h _ self.1 self.2.1 self.2.2.1 self.2.2.2

private theorem back_one {h : ℕ} {v : V} (ok : live (step h v) = true) : live v = true := by
  apply (gcdTest _).mpr
  intro d p a b c
  exact (gcdTest _).mp ok d p a
    ((Nat.dvd_mod_iff p).mpr (dvd_add (dvd_mul_of_dvd_right a h) b))
    ((Nat.dvd_mod_iff p).mpr (dvd_add (dvd_mul_of_dvd_right b (h-1)) c))

private theorem back_zero {h : ℕ} {v : V} (ok : live (scale h v) = true) : live v = true := by
  apply (gcdTest _).mpr
  intro d p a b c
  exact (gcdTest _).mp ok d p
    ((Nat.dvd_mod_iff p).mpr (dvd_mul_of_dvd_right a (h+1)))
    ((Nat.dvd_mod_iff p).mpr (dvd_mul_of_dvd_right b h))
    ((Nat.dvd_mod_iff p).mpr (dvd_mul_of_dvd_right c (h-1)))

private theorem period (a b : ℕ) :
    (a*((a*((a*((a*((a*b)%30))%30))%30))%30))%30 = (a*b)%30 := by
  have all : ∀ t : Fin 30, t.val^5 % 30 = t.val := by decide +kernel
  have e : a^5 % 30 = a % 30 := (Nat.pow_mod a 5 30).trans (all ⟨_,Nat.mod_lt a (by decide)⟩)
  simp only [Nat.mul_mod_mod]
  rw [show a*(a*(a*(a*(a*b)))) = a^5*b by ring,← Nat.mod_mul_mod,e,Nat.mod_mul_mod]

private theorem loop (h : ℕ) (x : V) :
    scale h (scale h (scale h (scale h (scale h x)))) = scale h x := by
  simp only [scale,period]

private theorem again {α : Type} {f : α → α} {x v : α}
    (e : f (f (f (f (f x)))) = f x) (a : v ∈ steps f x) : f v ∈ steps f x := by
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  rcases a with rfl | rfl | rfl | rfl | rfl <;> tauto

private theorem repeatFixed {k : ℕ} {v : V}
    (a : v ∈ high (k+1)) (h : live (scale (k+1) v) = true) :
    scale (k+1) v ∈ high (k+1) := by
  rw [high,List.mem_filter,List.mem_flatMap] at a ⊢
  obtain ⟨⟨w,hw,e⟩,_⟩ := a
  exact ⟨⟨w,hw,again (loop _ _) e⟩,h⟩

theorem high_mem (n : ℕ) (ok : live (state (wt n) n) = true) :
    state (wt n) n ∈ high (wt n) := by
  induction n using Nat.binaryRec with
  | zero => decide +kernel
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false,wt_even,state_zero] at ok ⊢
      specialize ih (back_zero ok)
      generalize wt n = h at ih ok ⊢
      cases h with
      | zero =>
        simp only [high,List.mem_singleton] at ih ⊢
        rw [ih]
        rfl
      | succ k => exact repeatFixed ih ok
    | true =>
      rw [Nat.bit_true,wt_odd,state_one le_rfl] at ok ⊢
      rw [high,List.mem_filter,List.mem_flatMap]
      exact ⟨⟨_,ih (back_one ok),List.mem_cons_self⟩,ok⟩

private theorem positive (x : ℕ) (ne : x ≠ 0) : 0 < wt x := by
  induction x using Nat.binaryRec with
  | zero => contradiction
  | bit b n ih =>
    cases b with
    | false =>
      rw [Nat.bit_false] at ne ⊢
      rw [wt_even]
      exact ih (by intro h; subst n; exact ne rfl)
    | true => rw [Nat.bit_true,wt_odd]; omega

private theorem repeatPair {k : ℕ} {u v : V} (a : (u,v) ∈ pairs (k+1))
    (hu : live (scale (k+2) u) = true) (hv : live (scale (k+2) v) = true) :
    (scale (k+2) u,scale (k+2) v) ∈ pairs (k+1) := by
  rw [pairs,List.mem_filter,List.mem_flatMap] at a ⊢
  obtain ⟨⟨w,hw,e⟩,_⟩ := a
  refine ⟨⟨w,hw,?_⟩,Bool.and_eq_true_iff.mpr ⟨hu,hv⟩⟩
  exact again (f:=Prod.map (scale (k+2)) (scale (k+2)))
    (by simp only [Prod.map,loop]) e

/-- The suffix r has its usual binary width s. No extra leading zero is
permitted in r. The pair tracks r and the word obtained by prefixing one. -/
theorem pair_mem {s r : ℕ} (bound : r < 2^s) (width : s = 0 ∨ 2^s ≤ 2*r)
    (ha : live (state (wt r+1) r) = true)
    (hb : live (state (wt r+1) (2^s+r)) = true) :
    (state (wt r+1) r, state (wt r+1) (2^s+r)) ∈ pairs (wt r) := by
  induction s generalizing r with
  | zero =>
    have : r = 0 := by simpa using bound
    subst r
    decide +kernel
  | succ s ih =>
    rw [pow_succ] at bound width
    have H : r / 2 < 2^s := by omega
    have W : s=0 ∨ 2^s ≤ 2*(r/2) := by
      cases s with
      | zero => exact Or.inl rfl
      | succ t => rw [pow_succ] at width ⊢; omega
    let n := r/2
    have hq : wt (2^s+n) = wt n+1 := by
      simpa [stretch] using stretch_weight H 0
    rcases Nat.mod_two_eq_zero_or_one r with h|h
    · have eq : r = 2*n := by unfold n; omega
      rw [eq,wt_even,state_zero] at ha
      rw [eq,wt_even,pow_succ',← mul_add,state_zero] at hb
      rw [eq,wt_even,state_zero,pow_succ',← mul_add,state_zero]
      have m := ih H W (back_zero ha) (back_zero hb)
      have nz : n ≠ 0 := by
        have := Nat.two_pow_pos s
        omega
      have pos := positive n nz
      change (state (wt n+1) n,state (wt n+1) (2^s+n)) ∈ pairs (wt n) at m
      generalize wt n = k at m ha hb pos ⊢
      cases k with
      | zero => omega
      | succ k => exact repeatPair m ha hb
    · have eq : r = 2*n+1 := by unfold n; omega
      rw [eq,wt_odd,state_one (by omega : wt n ≤ wt n+1)] at ha
      rw [eq,wt_odd,pow_succ',← add_assoc,← mul_add,state_one hq.le] at hb
      rw [eq,wt_odd,state_one (by omega : wt n ≤ wt n+1),pow_succ',← add_assoc,
        ← mul_add,state_one hq.le]
      rw [pairs,List.mem_filter,List.mem_flatMap]
      exact ⟨⟨_,ih H W (back_one ha) (back_one hb),List.mem_cons_self⟩,
        Bool.and_eq_true_iff.mpr ⟨ha,hb⟩⟩

end Window
end WordBases
