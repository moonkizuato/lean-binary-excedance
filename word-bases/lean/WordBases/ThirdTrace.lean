module
public import WordBases.ZeroHeights

/-! The suffix of a second-type pair must begin with 110,
then 4 modulo 12 further ones, then another zero. -/
@[expose] public section
namespace WordBases.Window.Head
open SequenceProofs RisingRows

variable {h s r d k m n : ℕ} {u v : Row}

/-- Read the suffix as 110, followed by i ones, one zero and j additional bits. -/
def Spaced (s r : ℕ) := ∃ i j : ℕ, i%12=4 ∧ s=i+4+j ∧ i+2≤wt r ∧
  (2*appendOnes 6 i)*2^j ≤ r ∧ r < (2*appendOnes 6 i+1)*2^j ∧
  ∃ tail, heights (s-3) r=(i+3)::tail

theorem Spaced.bit (p : Spaced s r) {b : ℕ} (hb : b≤1) (w : wt r≤wt (2*r+b)) :
    Spaced (s+1) (2*r+b) := by
  obtain ⟨i,j,a,e,g,l,t,u,z⟩ := p
  refine ⟨i,j+1,a,by omega,by omega,?_,?_,?_⟩
  · rw [pow_succ,← mul_assoc];omega
  · rw [pow_succ,← mul_assoc];omega
  rw [show s+1-3=s-3+1 by omega]
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · rw [add_zero,heights_even,z]
    exact ⟨u++[wt r+1],rfl⟩
  · rw [heights_odd,z]
    exact ⟨u,rfl⟩

theorem heights_ones (i : ℕ) : heights i (appendOnes 6 i)=[] := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← add_final,heights_odd,ih]

def Restricted (s r : ℕ) := Spaced s r ∧ Possible (heights (s-3) r)

inductive Trail (s r : ℕ) : Row → Row → Prop
  | alone (i : ℕ) (a : s=i+3) (b : r=appendOnes 6 i) (w : wt r=i+2) :
      Trail s r (0,1,1) (2,3,2)
  | more {x y} (a : Ahead x y) (w : 2≤wt r) (d : Spaced s r ∨ Rejected x y) :
      Trail s r x y

theorem Trail.one (p : Trail s r u v) : Trail (s+1) (2*r+1) u v := by
  cases p with
  | alone i l e w =>
    exact .alone (i+1) (by omega) (by rw [e,add_final]) (by rw [wt_odd,w])
  | more a w d =>
    exact .more a (by rw [wt_odd]; omega)
      (d.imp_left fun g => g.bit le_rfl (by rw [wt_odd]; omega))

theorem Trail.zero (p : Trail s r u v) :
    Trail (s+1) (2*r) (gap (wt r+1) u) (gap (wt r+1) v) := by
  cases p with
  | alone i l e w =>
    refine .more (openAhead (by omega)) (by rw [wt_even]; omega) ?_
    rcases next_residue (wt r+1) with a|a
    · left
      refine ⟨i,0,by omega,by omega,by rw [wt_even,w],?_⟩
      refine ⟨by simp [e],by simp [e],[],?_⟩
      rw [show s+1-3=i+1 by omega,heights_even,w,e,heights_ones]
      rfl
    · exact .inr a
  | more a w d =>
    refine .more (a.next (by omega)) (by rw [wt_even]; omega) ?_
    exact d.imp (fun g => g.bit (b:=0) (by decide) (by simp [wt_even]))
      (fun q => q.next a.zero _)

private theorem oppGap (k : ℕ) (x : Row) : opposite (gap k x) = gap k (opposite x) := by
  simp [opposite,gap]
  constructor <;> ring

theorem trace110 (l : 6*2^d ≤ r) (hi : r<7*2^d) :
    ∃ u v, Trail (d+3) r u v ∧
      opposite (lead (wt r+1) r)=scaleRow 3 u ∧
      lead (wt r+1) (2^(d+3)+r)=scaleRow 2 v ∧
      u=follow (0,1,1) (heights d r) ∧ v=follow (2,3,2) (heights d r) := by
  induction d generalizing r with
  | zero =>
    have e : r=6 := by norm_num at l hi; omega
    subst r
    exact ⟨_,_,Trail.alone 0 rfl rfl (by decide +kernel),by decide +kernel,by decide +kernel,rfl,rfl⟩
  | succ d ih =>
    rw [pow_succ] at l hi
    let n := r/2
    have b : 6*2^d≤n := by unfold n; omega
    have c : n<7*2^d := by unfold n; omega
    obtain ⟨x,y,p,e,f,ex,ey⟩ := ih b c
    have ok : n<2^(d+3) := by rw [pow_add]; omega
    have g : wt (2^(d+3)+n)=wt n+1 := by simpa [stretch] using stretch_weight ok 0
    rw [show d+1+3=d+3+1 by omega,pow_succ']
    rcases (show r=2*n ∨ r=2*n+1 by unfold n; omega) with eq|eq
    · rw [eq]
      refine ⟨_,_,p.zero,?_⟩
      rw [wt_even,← mul_add,lead_zero _ (Nat.succ_pos _),oppGap,e,scale_gap,
        lead_zero _ (Nat.succ_pos _),f,scale_gap]
      exact ⟨rfl,rfl,by rw [heights_even,follow_last,ex],by rw [heights_even,follow_last,ey]⟩
    · rw [eq]
      refine ⟨_,_,p.one,?_⟩
      rw [wt_odd,← add_assoc,← mul_add,
        lead_one (by omega : wt n ≤ wt n+1),lead_one g.le]
      exact ⟨e,f,by rw [heights_odd,ex],by rw [heights_odd,ey]⟩

theorem restrict_signed (wr : wt r+1=h) (wm : wt m=h) (wn : wt n=h)
    (p : Prefix110 s r) (a : minor h r m n=3) (b : minor h (2^s+r) m n=2) :
    Restricted s r := by
  obtain ⟨d,rfl,l,g⟩ := p
  obtain ⟨u,v,path,eu,ev,fu,fv⟩ := trace110 l g
  have t : Double 2 (scaleRow 3 u) (scaleRow 2 v) (lead (wt m) m) (lead (wt n) n) := by
    rw [← eu,← ev,wr,wm,wn]
    refine ⟨by decide,le_rfl,?_,?_⟩
    · have e := lead_det h r m n
      rw [a] at e
      simp only [opposite,det] at e ⊢
      linarith
    · rw [lead_det,b]
  obtain ⟨c,f⟩ := normalized t
  cases path with
  | alone => exact (lone_zero c f).elim
  | more a _ dis =>
    refine ⟨dis.resolve_right (fun q => q.finish a (fixed_lead m) (fixed_lead n) c f),?_⟩
    rw [show d+3-3=d by omega,Possible,← fu,← fv]
    exact ⟨Completes.opposes ⟨_,_,c,f⟩,(a.exclusions (fixed_lead m) (fixed_lead n) c f).1⟩

end WordBases.Window.Head
