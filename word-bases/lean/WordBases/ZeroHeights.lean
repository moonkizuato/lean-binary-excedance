module
public import WordBases.ThirdNext

/-! Ambient heights of the zeros after 110, read from left to right. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows
variable {u v : Row} {s t : List ℕ} {k l j : ℕ}

/-- Inspect the final d bits of r. The initial one of the longer row
is counted when recording a height. -/
def heights : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d+1, r => heights d (r/2) ++ (if r%2=0 then [wt r+1] else [])

theorem heights_even (d n : ℕ) :
    heights (d+1) (2*n) = heights d n ++ [wt n+1] := by
  rw [heights,wt_even,ite_eq_left (by omega),show 2*n/2=n by omega]

theorem heights_odd (d n : ℕ) :
    heights (d+1) (2*n+1) = heights d n := by
  rw [heights,ite_eq_right (by omega),show (2*n+1)/2=n by omega,List.append_nil]

def follow (u : Row) (s : List ℕ) := s.foldl (fun x k => gap k x) u

@[simp] theorem follow_last (u : Row) (s : List ℕ) (k : ℕ) :
    follow u (s++[k])=gap k (follow u s) := by simp [follow]

theorem follow_append (u : Row) (s t : List ℕ) :
    follow u (s++t)=follow (follow u s) t := by simp [follow]

theorem Opposes.before (h : Opposes (follow u s) (follow v s)) : Opposes u v := by
  induction s generalizing u v with
  | nil => exact h
  | cons k s ih => exact (ih (u:=gap k u) (v:=gap k v) h).back

theorem follow_zero (z : u.1=0) (s : List ℕ) : (follow u s).1=0 := by
  induction s generalizing u with
  | nil => exact z
  | cons k s ih => exact ih (u:=gap k u) (by simp [gap,z])

theorem follow_div {d : ℤ} (z : u.1=0) (h : d∣u.2.1) (s : List ℕ) :
    d∣(follow u s).2.1 := by
  induction s generalizing u with
  | nil => exact h
  | cons k s ih =>
    apply ih (u:=gap k u) (by simp [gap,z])
    simp only [gap,z,mul_zero,zero_add]
    exact dvd_mul_of_dvd_right h _

theorem follow_member (z : u.1=0) (h : k∈s) : (k:ℤ)∣(follow u s).2.1 := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  rw [follow_append]
  let v := follow u a
  have p : v.1=0 := follow_zero z a
  apply follow_div (u:=gap k v) (by simp [gap,p]) _ b
  simp only [gap,p,mul_zero,zero_add]
  exact dvd_mul_right _ _

def Possible (s : List ℕ) :=
  Opposes (follow (0,1,1) s) (follow (2,3,2) s) ∧ ¬ 3∣(follow (0,1,1) s).2.1

theorem Possible.prefix (h : Possible (s++t)) : Possible s := by
  simp only [Possible,follow_append] at h
  exact ⟨h.1.before,fun d => h.2 (follow_div (follow_zero rfl s) d t)⟩

theorem Possible.avoid (h : Possible s) (a : k∈s) : ¬ 3∣k := by
  intro d
  exact h.2 (dvd_trans (show 3∣(k:ℤ) by omega) (follow_member rfl a))

theorem Possible.even_tail (h : Possible (s++k::t)) (a : 2∣k) (b : l∈t) : 2∣l := by
  obtain ⟨x,y,rfl⟩ := List.append_of_mem b
  have p : Possible ((s++k::x)++l::y) := by simpa using h
  let u := follow (0,1,1) (s++k::x)
  let v := follow (2,3,2) (s++k::x)
  have z : u.1=0 := follow_zero rfl _
  have e : 2∣u.2.1 := dvd_trans (show 2∣(k:ℤ) by omega)
    (follow_member rfl (by simp))
  have q : Opposes (follow (gap l u) y) (follow (gap l v) y) := by
    have := p.1
    rw [follow_append _ _ (l::y),follow_append _ _ (l::y)] at this
    exact this
  by_contra ne
  have bad : Multiple 2 (gap l u) := by
    simp only [Multiple,gap,z,mul_zero,zero_add]
    exact ⟨dvd_zero _,dvd_mul_of_dvd_right e _,
      dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_left (by omega) _)⟩
  obtain ⟨a,g,_⟩ := q.before
  have := bad.dot_dvd a
  rw [g] at this
  omega

theorem Possible.third (h : Possible (k::l::s)) (a : k%12=7) :
    l%2=1 ∧ (k%8=7 → l%4=3) := by
  have q : Opposes (follow (gap l (lightAt k)) s) (follow (gap l (fullAt k)) s) := h.1
  exact ⟨third_odd (by omega) q.before,fun e => third_seven e q.before⟩

theorem Possible.fourth (h : Possible (k::l::j::s)) (a : k%8=7) :
    j%4=0 ∧ ∀ i∈s, 2∣i := by
  have q : Opposes (follow (gap j (gap l (lightAt k))) s)
      (follow (gap j (gap l (fullAt k))) s) := h.1
  have e := fourth_seven a q.before
  exact ⟨e,fun i p => Possible.even_tail (s:=[k,l]) (t:=s) (k:=j) h (by omega) p⟩

end WordBases.Window.Head
