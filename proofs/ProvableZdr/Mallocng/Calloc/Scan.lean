import ProvableZdr.Mallocng.Calloc.Area

namespace ProvableZdr.Mallocng.Calloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin KeptBytes CalleeSavedKept)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

/-- At the call block RDI minus RDX is the start of the page fragment. -/
structure Fragment (c : Call) (p q : BitVec 64) (k : Nat) (v : Regs) : Prop extends Back c p v where
  page : word v 5 = 4096
  dst : word v 7 - word v 2 = q
  len : (word v 2).toNat = k

structure Scan (c : Call) (p q : BitVec 64) (i : Nat) (v : Regs) : Prop extends Back c p v where
  page : word v 5 = 4096
  top : word v 0 = q+4096
  cursor : word v 2 = pos q (16*i)
  floor : word v 7 = q

private theorem dec_cursor (q : BitVec 64) (i : Nat) : pos q (16*(i+1))-16 = pos q (16*i) := by
  simp only [pos,Nat.mul_succ,BitVec.ofNat_add]; bv_omega

private theorem scan_done {c p q i v m} (s : Back c p v) (page : word v 5=4096)
    (top : word v 0=q+4096) (cur : word v 2=pos q (16*i)) (small : i ≤ 256)
    (eq : word v 7 = word v 2) :
    ∃ w, StepsLe image 3 (blk 18 Fn.calloc.b18 v m []) (blk 19 Fn.calloc.b19 w m []) ∧ Fragment c p q (16*i) w := by
  have val : word v 2 + (word v 5 - word v 0) = BitVec.ofNat 64 (16*i) := by rw [cur,page,top]; unfold pos; bv_omega
  have step : ∃ w, (blk 18 Fn.calloc.b18 v m []).blockStep image = .next (blk 19 Fn.calloc.b19 w m []) ∧ Fragment c p q (16*i) w := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b18_eval]
    refine ⟨?_,?jump,?_⟩
    case jump => calloc_jump
    refine ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,page,?_,?_⟩
    · change word v 7 - (word v 2+(word v 5-word v 0))=q; rw [val,eq,cur]; unfold pos; bv_omega
    · change (word v 2 + (word v 5 - word v 0)).toNat = 16*i
      rw [val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨w,go,r⟩ := step
  exact ⟨w,StepsLe.blockAt lookup go (by decide),r⟩

private theorem scan_hit {c p q i v m} (s : Scan c p q i v) (small : i ≤ 256) :
    ∃ w, StepsLe image 4 (blk 17 Fn.calloc.b17 v m []) (blk 19 Fn.calloc.b19 w m []) ∧ Fragment c p q (16*i) w := by
  -- The move installs the cursor instead of the page floor for the subtraction in block 19.
  have jump : ∃ w, (blk 17 Fn.calloc.b17 v m []).blockStep image = .next (blk 18 Fn.calloc.b18 w m []) ∧
      Back c p w ∧ word w 5=4096 ∧ word w 0=q+4096 ∧ word w 2=pos q (16*i) ∧ word w 7=word w 2 := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b17_eval]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,s.cursor,rfl⟩
  obtain ⟨u,j,b,bp,top,cur,eq⟩ := jump
  obtain ⟨w,tail_,r⟩ := scan_done (m:=m) b bp top cur small eq
  exact ⟨w,(StepsLe.blockAt lookup j (n:=1) (by decide)).trans tail_,r⟩

private theorem scan_test {c p q i v m} (s : Scan c p q i v) (small : i ≤ 256) :
    ∃ w, (blk 15 Fn.calloc.b15 v m []).blockStep image = .next
      (if i=0 then blk 18 Fn.calloc.b18 w m [] else blk 16 Fn.calloc.b16 w m []) ∧ Scan c p q i w := by
  have test : (word v 2 == word v 7) = decide (i=0) := by
    rw [s.cursor,s.floor]; by_cases z : i=0
    · simp [z,pos]
    · have ne : pos q (16*i) ≠ q := by
        intro eq; have zero : BitVec.ofNat 64 (16*i)=0 := by unfold pos at eq; bv_omega
        have h := congrArg BitVec.toNat zero; change (16*i)%2^64=0 at h; omega
      simp [z,ne]
  unfold word at test; rw [Thread.blockStep_enter lookup,Fn.calloc.b15_eval,cmpSpec_ZF,test]
  by_cases z : i=0
  · subst i; simp only [decide_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,s.cursor,s.floor⟩
  · simp only [z,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,s.cursor,s.floor⟩

private theorem vector_test {c p q i v m} (s : Scan c p q (i+1) v) (rd : Readable m (word v 2-16) 16) :
    (∃ w, (blk 16 Fn.calloc.b16 v m []).blockStep image = .next (blk 14 Fn.calloc.b14 w m []) ∧ Scan c p q (i+1) w) ∨
    (∃ w, (blk 16 Fn.calloc.b16 v m []).blockStep image = .next (blk 17 Fn.calloc.b17 w m []) ∧ Scan c p q (i+1) w) := by
  unfold word at rd; rw [Thread.blockStep_enter lookup,Fn.calloc.b16_eval,ite_eq_left rd]
  split
  · left; refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,s.cursor,s.floor⟩
  · right; refine ⟨?_,?go,?_⟩
    case go => calloc_jump
    exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,s.cursor,s.floor⟩

private theorem advance {c p q i v m} (s : Scan c p q (i+1) v) :
    ∃ w, (blk 14 Fn.calloc.b14 v m []).blockStep image = .next (blk 15 Fn.calloc.b15 w m []) ∧ Scan c p q i w := by
  rw [Thread.blockStep_enter lookup,Fn.calloc.b14_eval]
  refine ⟨?_,?go,?_⟩
  case go => calloc_jump
  exact ⟨⟨s.ptr,s.sp,s.ctrl,s.df⟩,s.page,s.top,by change word v 2-16=_; rw [s.cursor,dec_cursor],s.floor⟩

theorem scan_page {c m₀ m p n base} (a : Area c m₀ p n) (f : ClearFrame c m₀ m p n) (hi : base+4096 ≤ n)
    (i : Nat) (small : i ≤ 256) {v} (s : Scan c p (pos p base) i v) :
    ∃ w k, StepsLe image (12*i+6) (blk 15 Fn.calloc.b15 v m []) (blk 19 Fn.calloc.b19 w m []) ∧
      Fragment c p (pos p base) k w ∧ k ≤ 4096 := by
  obtain ⟨u,test,r⟩ := scan_test (m:=m) s small
  cases i with
  | zero =>
    rw [ite_eq_left rfl] at test
    obtain ⟨w,finish,end_⟩ := scan_done (m:=m) r.toBack r.page r.top r.cursor small (by rw [r.floor,r.cursor]; simp [pos])
    exact ⟨w,0,((StepsLe.blockAt lookup test (n:=2) (by decide)).trans finish).mono (by decide),end_,by decide⟩
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i)] at test
    have at_ : word u 2-16 = pos p (base+16*i) := by rw [r.cursor,dec_cursor]; simp [pos,BitVec.ofNat_add,BitVec.add_assoc]
    have sub := a.sub (i:=base+16*i) (k:=16) (by omega)
    rcases vector_test r (at_ ▸ f.readable (a.read.sub sub.1 sub.2)) with ⟨w,vec,r'⟩ | ⟨w,vec,r'⟩
    · obtain ⟨x,next,r''⟩ := advance (m:=m) r'
      obtain ⟨y,k,tail_,end_,size⟩ := scan_page a f hi i (by omega) r''
      exact ⟨y,k,(((StepsLe.blockAt lookup test (n:=2) (by decide)).trans (StepsLe.blockAt lookup vec (n:=7) (by decide))).trans
        (StepsLe.blockAt lookup next (n:=1) (by decide)) |>.trans tail_).mono (by omega),end_,size⟩
    · obtain ⟨y,tail_,end_⟩ := scan_hit (m:=m) r' small
      exact ⟨y,_,(((StepsLe.blockAt lookup test (n:=2) (by decide)).trans (StepsLe.blockAt lookup vec (n:=7) (by decide))).trans tail_).mono
        (by omega),end_,by omega⟩

end ProvableZdr.Mallocng.Calloc
