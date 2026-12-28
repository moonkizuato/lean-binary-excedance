module
public import WordBases.EightMarks

/-! Retain every subset not ruled out by a certified linear functional. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Eight
open SequenceProofs RisingRows Matrix Finset

def common : List ℕ → ℕ
  | [] => 2^45-1
  | a::as => mark a &&& common as

theorem bit_common (i : ℕ) (L : List ℕ) :
    (common L).testBit i = true ↔ i<45 ∧ ∀ a ∈ L, (mark a).testBit i = true := by
  induction L with
  | nil => rw [common,Nat.testBit_two_pow_sub_one]; simp
  | cons a L ih => simp [common,Nat.testBit_and,ih,and_left_comm]

theorem clear (W : Fin 8 → ℕ) (good : (Tiles.diagonal 0 W).det^2=1)
    (L : List ℕ) (sub : ∀ a ∈ L, a ∈ pool) (eq : L.toFinset = codes W) :
    common L = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hit : (common L).testBit i=true
  · obtain ⟨hi,h⟩ := (bit_common i L).mp hit
    let j : Fin 45 := ⟨i,hi⟩
    obtain ⟨p,v,k,e⟩ : ∃ p v k, tests j = (p,v,k) := ⟨_,_,_,rfl⟩
    have line := all_lines j
    simp only [lineOK,e,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at line
    exfalso
    apply line.1
    apply obstruction good
    intro r
    have a : W r ∈ L := by
      rw [← List.mem_toFinset,eq]
      exact mem_image_of_mem W (mem_univ _)
    have b := line.2 (W r) (sub _ a)
    have t : (mark (W r)).testBit j.val = true := h _ a
    simp only [t,Bool.not_true,Bool.false_or,decide_eq_true_eq] at b
    change p ∣ ∑ q : Fin 8, (B (W r) (0+q.val+1):ℤ) * v q
    simpa only [← dot_sum,Nat.zero_add,fun q => raw_valid _ (sub _ a) q] using b
  · simp [Bool.eq_false_iff.mpr hit]

def raw : List (List ℕ) :=
  (lights.sublistsLen 1).flatMap fun a =>
    (middle.sublistsLen 3).flatMap fun b =>
      (heavy.sublistsLen 4).map fun c => a ++ b ++ c

def kept := raw.filter fun L => common L == 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 22000000 in
theorem survivor_count : kept.length = 8 := by
  decide +kernel

theorem raw_pool (L : List ℕ) (h : L ∈ raw) (x : ℕ) (hx : x ∈ L) : x ∈ pool := by
  obtain ⟨a,ha,b'⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,c'⟩ := List.mem_flatMap.mp b'
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp c'
  simp only [pool,List.mem_append] at hx ⊢
  rcases hx with (q|q)|q
  · exact .inl (.inl ((List.mem_sublistsLen.mp ha).1.subset q))
  · exact .inl (.inr ((List.mem_sublistsLen.mp hb).1.subset q))
  exact .inr ((List.mem_sublistsLen.mp hc).1.subset q)

end WordBases.Pieces.WindowPoly.Eight
