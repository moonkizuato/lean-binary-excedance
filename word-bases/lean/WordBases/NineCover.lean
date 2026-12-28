module
public import WordBases.NineData

/-! Each 1-bit certifies a divisibility. A surviving collection must
avoid a common bit, even if extra rows are included in the test. -/
@[expose] public section
namespace WordBases.Pieces.WindowPoly.Nine
open SequenceProofs RisingRows Matrix Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem rows_valid : ∀ a ∈ pool, ∀ i : Fin 8, row a i = nodeRow a i := by
  decide +kernel

def lineOK (j : Fin 91) :=
  let (p,v,k) := tests j
  decide (¬p ∣ v k) && pool.all (fun a => !(mark a).testBit j.val || decide (p ∣ Eight.dot (row a) v))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 50000000 in
theorem all_lines : ∀ j : Fin 91, lineOK j = true := by
  decide +kernel

def common : List Node → ℕ
  | [] => 2^91-1
  | a::as => mark a &&& common as

theorem bit_common (i : ℕ) (L : List Node) :
    (common L).testBit i = true ↔ i<91 ∧ ∀ a ∈ L, (mark a).testBit i = true := by
  induction L with
  | nil => rw [common,Nat.testBit_two_pow_sub_one]; simp
  | cons a L ih => simp [common,Nat.testBit_and,ih,and_left_comm]

theorem clear {M : Matrix (Fin 8) (Fin 8) ℤ} (good : M.det^2=1)
    {tag : Fin 8 → Node} (inc : ∀ i, tag i ∈ pool) (data : ∀ i, M i=nodeRow (tag i))
    {L : List Node} (sub : ∀ i, tag i ∈ L) : common L = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hit : (common L).testBit i=true
  · obtain ⟨hi,h⟩ := (bit_common i L).mp hit
    let j : Fin 91 := ⟨i,hi⟩
    obtain ⟨p,v,k,e⟩ : ∃ p v k, tests j = (p,v,k) := ⟨_,_,_,rfl⟩
    have line := all_lines j
    simp only [lineOK,e,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at line
    exfalso
    apply line.1
    apply obstruction good
    intro r
    have b := line.2 (tag r) (inc r)
    have t : (mark (tag r)).testBit j.val = true := h _ (sub r)
    simp only [t,Bool.not_true,Bool.false_or,decide_eq_true_eq] at b
    change p ∣ ∑ q : Fin 8, M r q * v q
    rw [data]
    simpa only [← Eight.dot_sum,fun q => rows_valid _ (inc r) q] using b
  · simp [Bool.eq_false_iff.mpr hit]

def useful := (heavy.sublistsLen 4).filter fun c => common (lights++middle++c) == 0

def kept : List (List Node) :=
  useful.flatMap fun c =>
    (lights.sublistsLen 1).flatMap fun a =>
      ((middle.sublistsLen 3).map (fun b => a++b++c)).filter (fun L => common L == 0)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 80000000 in
theorem survivor_count : kept.length = 9 := by
  decide +kernel

end WordBases.Pieces.WindowPoly.Nine
