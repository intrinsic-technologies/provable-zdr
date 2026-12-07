import ProvableZdr.Llama2c.Musl.Fn.MemchrSpan
import ProvableZdr.Llama2c.Musl.Fn.Memchr
import X86Proofs.Refine.Lemma.Norm

/-! Machine execution of memchr from the RBX push through the aligned word scan and byte tail. -/

namespace ProvableZdr.Llama2c.Memchr
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private structure Pushed (c : Call) (v : Regs) : Prop where
  sp : word v 4 = c.rsp-8
  rbp : word v 5 = word c.args 5
  r12 : word v 12 = word c.args 12
  r13 : word v 13 = word c.args 13
  r14 : word v 14 = word c.args 14
  r15 : word v 15 = word c.args 15
  controls : savedControls v = savedControls c.args

private theorem Pushed.keep {c v w} (h : Pushed c v) (k : Keep v w) : Pushed c w := by
  obtain ⟨_,sp,bp,r12,r13,r14,r15,ctrl⟩ := k
  exact ⟨(congrArg (Value.get 64) sp).trans h.sp,(congrArg (Value.get 64) bp).trans h.rbp,
    (congrArg (Value.get 64) r12).trans h.r12,(congrArg (Value.get 64) r13).trans h.r13,
    (congrArg (Value.get 64) r14).trans h.r14,(congrArg (Value.get 64) r15).trans h.r15,ctrl.trans h.controls⟩

private theorem pop_return (c : Call) (v : Regs) (ok : Scratch c) (saved : Pushed c v) :
    ∃ o, ExecWithin image 2 (block 17 Fn.memchr.b17 v (spilled c)) o ∧ c.Returns o ∧
      o.store = spilled c ∧ word o.values 0 = word v 0 := by
  have kept := KeptBytes.store c.mem (c.rsp-8) (word c.args 3)
  have sp : Value.get 64 v[4] = c.rsp-8 := saved.sp
  have add : c.rsp-8+8 = c.rsp := by bv_omega
  have top : memLoad (spilled c) c.rsp 64 = c.ret := kept.load ok.ret.1.1 (by simpa using ok.apart)
  have bx : memLoad (spilled c) (c.rsp-8) 64 = word c.args 3 :=
    memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ ok.write
  have fin : ∃ o, (block 17 Fn.memchr.b17 v (spilled c)).blockStep image = .done o ∧
      c.Returns o ∧ o.store = spilled c ∧ word o.values 0 = word v 0 := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b17_eval,sp,add,top]
    erw [ite_eq_left (kept.readable ok.read),ite_eq_left (And.intro (kept.readable ok.ret.1) ok.ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,by change c.rsp-8+16 = c.rsp+8; bv_omega,bx,saved.rbp,saved.r12,saved.r13,saved.r14,saved.r15,saved.controls⟩,rfl,rfl⟩
  obtain ⟨o,done_,post⟩ := fin
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide : (Fn.memchr.counts 17).length ≤ 2),post⟩

private theorem tail (c : Call) (ok : Scratch c) (b : BitVec 8) (d n : Nat) (p : Ptr) (v : Regs)
    (span : Span (spilled c) p n d b) (bound : n < 2^64) (saved : Pushed c v)
    (ptr : word v 0 = p) (len : word v 2 = BitVec.ofNat 64 n) (needle : (word v 6).setWidth 32 = b.setWidth 32) :
    ∃ o, ExecWithin image (7*d+7) (block 15 Fn.memchr.b15 v (spilled c)) o ∧
      c.Returns o ∧ o.store = spilled c ∧ word o.values 0 = answer p n d := by
  induction d generalizing p n v with
  | zero =>
    cases n with
    | zero =>
      have toZero : ∃ w, (block 15 Fn.memchr.b15 v (spilled c)).blockStep image =
          .next (block 18 Fn.memchr.b18 w (spilled c)) ∧ Keep v w := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b15_eval]
        unfold word at len; rw [len]
        change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
        simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _⟩
      obtain ⟨w,z,k⟩ := toZero
      have done_ : ∃ u, (block 18 Fn.memchr.b18 w (spilled c)).blockStep image =
          .next (block 17 Fn.memchr.b17 u (spilled c)) ∧ Keep w u ∧ word u 0 = 0 := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b18_eval]
        simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _,rfl⟩
      obtain ⟨u,fin,ku,val⟩ := done_
      obtain ⟨o,exec,ret,mem,ax⟩ := pop_return c u ok ((saved.keep k).keep ku)
      exact ⟨o,(((StepsLe.blockAt lookup z (by decide : max 1 (Fn.memchr.counts 15).length ≤ 2)).trans
        (StepsLe.blockAt lookup fin (by decide : max 1 (Fn.memchr.counts 18).length ≤ 2))).exec exec).mono (by decide),ret,mem,ax.trans val⟩
    | succ n =>
      have head := span.hit (by omega)
      have rd := span.byte 0 (by decide) (by omega)
      simp at head rd
      have nz : word v 2 ≠ 0 := by rw [len]; intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt bound] at this
      have test_ : ∃ w, (block 15 Fn.memchr.b15 v (spilled c)).blockStep image =
          .next (block 16 Fn.memchr.b16 w (spilled c)) ∧ Keep v w ∧ word w 0 = p ∧ (word w 6).setWidth 32 = b.setWidth 32 := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b15_eval]
        unfold word at nz
        simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,nz,↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _,ptr,needle⟩
      obtain ⟨w,step,k,ax,bn⟩ := test_
      have match_ : ∃ u, (block 16 Fn.memchr.b16 w (spilled c)).blockStep image =
          .next (block 17 Fn.memchr.b17 u (spilled c)) ∧ Keep w u ∧ word u 0 = p := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b16_eval]
        unfold word at ax bn; rw [ax,bn,ite_eq_left rd,head]
        simp only [cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _,ax⟩
      obtain ⟨u,match_,ku,arg⟩ := match_
      obtain ⟨o,exec,ret,mem,val⟩ := pop_return c u ok ((saved.keep k).keep ku)
      exact ⟨o,((StepsLe.blockAt lookup step (by decide : max 1 (Fn.memchr.counts 15).length ≤ 2)).trans
        (StepsLe.blockAt lookup match_ (by decide : max 1 (Fn.memchr.counts 16).length ≤ 3))).exec exec,ret,mem,by simpa [answer] using val.trans arg⟩
  | succ d ih =>
    have limit := span.limit
    cases n with
    | zero => omega
    | succ n =>
      have rd := span.byte 0 (by omega) (by omega)
      have skip := span.skip 0 (by omega)
      simp at skip rd
      have nz : word v 2 ≠ 0 := by rw [len]; intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt bound] at this
      have path : ∃ w, (block 15 Fn.memchr.b15 v (spilled c)).blockStep image =
          .next (block 16 Fn.memchr.b16 w (spilled c)) ∧ Keep v w ∧ word w 0 = p ∧ word w 2 = word v 2 ∧
          (word w 6).setWidth 32 = b.setWidth 32 := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b15_eval]
        unfold word at nz
        simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,nz,↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _,ptr,rfl,needle⟩
      obtain ⟨w,path,k,ax,dx,bn⟩ := path
      have miss : ∃ u, (block 16 Fn.memchr.b16 w (spilled c)).blockStep image =
          .next (block 14 Fn.memchr.b14 u (spilled c)) ∧ Keep w u ∧ word u 0 = p ∧ word u 2 = word v 2 ∧
          (word u 6).setWidth 32 = b.setWidth 32 := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b16_eval]
        unfold word at ax bn; rw [ax,bn,ite_eq_left rd]
        simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr (different32 skip),Bool.not_false,↓reduceIte,
          Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        exact ⟨_,rfl,Keep.refl _,ax,dx,bn⟩
      obtain ⟨u,miss,l,a,bx,br⟩ := miss
      have advance : ∃ y, (block 14 Fn.memchr.b14 u (spilled c)).blockStep image =
          .next (block 15 Fn.memchr.b15 y (spilled c)) ∧ Keep u y ∧ word y 0 = p+1 ∧ word y 2 = BitVec.ofNat 64 n ∧
          (word y 6).setWidth 32 = b.setWidth 32 := by
        rw [Thread.blockStep_enter lookup,Fn.memchr.b14_eval]
        simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
        refine ⟨_,rfl,Keep.refl _,congrArg (·+1) a,?_,br⟩
        change word u 2-1 = _; rw [bx,len]; bv_omega
      obtain ⟨y,advance,j,ptr',len',needle'⟩ := advance
      have next : Span (spilled c) (p+1) n d b := span.advance (step := 1) (by omega)
      obtain ⟨o,exec,ret,mem,value⟩ := ih n (p+1) y next (by omega) (((saved.keep k).keep l).keep j) ptr' len' needle'
      have pathSteps := ((StepsLe.blockAt lookup path (by decide : max 1 (Fn.memchr.counts 15).length ≤ 2)).trans
        (StepsLe.blockAt lookup miss (by decide : max 1 (Fn.memchr.counts 16).length ≤ 3))).trans
        (StepsLe.blockAt lookup advance (by decide : max 1 (Fn.memchr.counts 14).length ≤ 2))
      exact ⟨o,(pathSteps.exec exec).mono (by omega),ret,mem,value.trans (answer_advance p limit (step := 1) (by omega))⟩


private theorem maskedLen (n : Nat) (h : n < 2^64) :
    BitVec.ofNat 64 n &&& 0xfffffffffffffff8 = BitVec.ofNat 64 ((n/8)*8) := by
  have mask : (0xfffffffffffffff8 : Ptr) = BitVec.allOnes 64 <<< (3 : Nat) := by decide
  rw [mask,←BitVec.shiftLeft_ushiftRight]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt h]

private theorem aligned_next (p : Ptr) (h : aligned p) : aligned (p+8) := by
  have step : ∀ x : BitVec 8, x &&& 7 = 0 → (x+8) &&& 7 = 0 := by decide +kernel
  simpa [aligned,BitVec.setWidth_add] using step (p.setWidth 8) h

private def wordEnd (p : Ptr) (n : Nat) := BitVec.ofNat 64 (n/8*8)+p

private theorem at_end (p : Ptr) (n : Nat) (bound : n < 2^64) : p = wordEnd p n ↔ n < 8 := by
  constructor
  · intro eq
    have z : BitVec.ofNat 64 (n/8*8) = 0 := by unfold wordEnd at eq; bv_omega
    have fits : n/8*8 < 2^64 := by omega
    have h := congrArg BitVec.toNat z
    simp [Nat.mod_eq_of_lt fits] at h
    omega
  · intro h
    have z : n/8 = 0 := by omega
    simp [wordEnd,z]

private theorem wordEnd_next (p : Ptr) {n : Nat} (whole : 8 ≤ n) : wordEnd (p+8) (n-8) = wordEnd p n := by
  have eq : n/8*8 = (n-8)/8*8+8 := by omega
  unfold wordEnd; rw [eq,BitVec.ofNat_add]; bv_omega

private structure Words (c : Call) (p : Ptr) (n : Nat) (b : BitVec 8) (v : Regs) : Prop where
  pushed : Pushed c v
  ax : word v 0 = wordEnd p n
  ptr : word v 1 = p
  last : word v 10 = p+BitVec.ofNat 64 n
  needle : (word v 6).setWidth 32 = b.setWidth 32
  low : word v 3 = 0xfefefefefefefeff
  repeatByte : word v 9 = WordScan.broadcast b
  high : word v 11 = 0x8080808080808080

private theorem words (c : Call) (ok : Scratch c) (b : BitVec 8) (d n : Nat) (p : Ptr) (v : Regs)
    (span : Span (spilled c) p n d b) (bound : n < 2^64) (aln : aligned p) (live : Words c p n b v) :
    ∃ o, ExecWithin image (7*d+20) (block 11 Fn.memchr.b11 v (spilled c)) o ∧ c.Returns o ∧
      o.store = spilled c ∧ word o.values 0 = answer p n d := by
  induction d using Nat.strongRecOn generalizing n p v with
  | ind d ih =>
    have start : ∃ w, (block 11 Fn.memchr.b11 v (spilled c)).blockStep image = .next
        (if n < 8 then block 15 Fn.memchr.b15 w (spilled c) else block 12 Fn.memchr.b12 w (spilled c)) ∧
        Words c p n b w ∧ word w 2 = BitVec.ofNat 64 n := by
      have cond : (Value.get 64 v[1] = Value.get 64 v[0]) ↔ n < 8 := by
        change word v 1 = word v 0 ↔ _; rw [live.ptr,live.ax,at_end p n bound]
      rw [Thread.blockStep_enter lookup,Fn.memchr.b11_eval]
      simp only [cmpSpec_ZF,beq_iff_eq,cond]
      split <;> simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;>
        refine ⟨_,rfl,⟨live.pushed.keep (Keep.refl _),live.ax,live.ptr,live.last,live.needle,live.low,live.repeatByte,live.high⟩,?_⟩ <;>
        change word v 10 - word v 1 = _ <;> rw [live.last,live.ptr] <;> bv_omega
    obtain ⟨w,start,st,len⟩ := start
    have first := StepsLe.blockAt lookup start (by decide : max 1 (Fn.memchr.counts 11).length ≤ 4)
    by_cases small : n < 8
    · rw [ite_eq_left small] at first
      have ptr := st.ax.trans ((at_end p n bound).mpr small).symm
      obtain ⟨o,ex,post⟩ := tail c ok b d n p w span bound st.pushed ptr len st.needle
      exact ⟨o,(first.exec ex).mono (by omega),post⟩
    · rw [ite_eq_right small] at first
      have wide : Readable (spilled c) p 8 := by
        simpa using span.wide 0 (by omega) (by simpa using aln) (by omega)
      have scan : ∃ u, (block 12 Fn.memchr.b12 w (spilled c)).blockStep image = .next
          (if 8 ≤ d then block 10 Fn.memchr.b10 u (spilled c) else block 13 Fn.memchr.b13 u (spilled c)) ∧
          Words c p n b u ∧ word u 2 = BitVec.ofNat 64 n := by
        have ptr : Value.get 64 w[1] = p := st.ptr
        have sub : Value.get 64 w[3] = 0xfefefefefefefeff := st.low
        have rep : Value.get 64 w[9] = WordScan.broadcast b := st.repeatByte
        have high : Value.get 64 w[11] = 0x8080808080808080 := st.high
        rw [Thread.blockStep_enter lookup,Fn.memchr.b12_eval,ptr,rep,sub,high,ite_eq_left wide]
        have clear := span.clear_word (by omega : 8 ≤ n)
        unfold WordScan.mark at clear
        simp only [Refine.testFlags_ZF,beq_iff_eq,clear]
        split <;> simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;>
          exact ⟨_,rfl,⟨st.pushed.keep (Keep.refl _),st.ax,st.ptr,st.last,st.needle,st.low,st.repeatByte,st.high⟩,len⟩
      obtain ⟨u,scan,su,dx⟩ := scan
      have both := first.trans (StepsLe.blockAt lookup scan (by decide : max 1 (Fn.memchr.counts 12).length ≤ 7))
      by_cases skip : 8 ≤ d
      · rw [ite_eq_left skip] at both
        have plus : p + BitVec.ofNat 64 n = (p+8)+BitVec.ofNat 64 (n-8) := by
          have e : n = 8+(n-8) := by omega
          conv => lhs; rw [e,BitVec.ofNat_add,←BitVec.add_assoc]
          rfl
        have next : ∃ y, (block 10 Fn.memchr.b10 u (spilled c)).blockStep image =
            .next (block 11 Fn.memchr.b11 y (spilled c)) ∧ Words c (p+8) (n-8) b y := by
          rw [Thread.blockStep_enter lookup,Fn.memchr.b10_eval]
          simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
          exact ⟨_,rfl,⟨su.pushed.keep (Keep.refl _),su.ax.trans (wordEnd_next p (by omega)).symm,
            congrArg (·+8) su.ptr,su.last.trans plus,su.needle,su.low,su.repeatByte,su.high⟩⟩
        obtain ⟨y,next,sy⟩ := next
        obtain ⟨o,ex,ret,mem,val⟩ := ih (d-8) (by omega) (n-8) (p+8) y (span.advance skip) (by omega) (aligned_next _ aln) sy
        have link := both.trans (StepsLe.blockAt lookup next (by decide : max 1 (Fn.memchr.counts 10).length ≤ 1))
        exact ⟨o,(link.exec ex).mono (by omega),ret,mem,val.trans (answer_advance p span.limit skip)⟩
      · rw [ite_eq_right skip] at both
        have short : ∃ y, (block 13 Fn.memchr.b13 u (spilled c)).blockStep image =
            .next (block 15 Fn.memchr.b15 y (spilled c)) ∧ Pushed c y ∧ word y 0 = p ∧
            word y 2 = BitVec.ofNat 64 n ∧ (word y 6).setWidth 32 = b.setWidth 32 := by
          rw [Thread.blockStep_enter lookup,Fn.memchr.b13_eval]
          simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
          exact ⟨_,rfl,su.pushed.keep (Keep.refl _),su.ptr,dx,su.needle⟩
        obtain ⟨y,short,sy,ptr,dx,needle⟩ := short
        obtain ⟨o,ex,post⟩ := tail c ok b d n p y span bound sy ptr dx needle
        have link := both.trans (StepsLe.blockAt lookup short (by decide : max 1 (Fn.memchr.counts 13).length ≤ 2))
        exact ⟨o,(link.exec ex).mono (by omega),post⟩

private theorem signByte : ∀ b : BitVec 8, (b.setWidth 32).signExtend 64 = b.setWidth 64 := by decide +kernel

private structure Prepared (v u : Regs) : Prop where
  sp : word u 4 = word v 4 - 8
  bp : u[5] = v[5]
  r12 : u[12] = v[12]
  r13 : u[13] = v[13]
  r14 : u[14] = v[14]
  r15 : u[15] = v[15]
  ctrl : savedControls u = savedControls v
  ax : word u 0 = (word v 2 &&& 0xfffffffffffffff8) + word v 1
  ptr : word u 1 = word v 1
  last : word u 10 = word v 1+word v 2
  needle : word u 6 = word v 6
  low : word u 3 = 0xfefefefefefefeff
  rep : word u 9 = (BitVec.signExtend 64 ((word v 6).setWidth 32))*0x0101010101010101
  high : word u 11 = 0x8080808080808080

private theorem prepare (v : Regs) (m : KernelData) (guard : Writable image.code m (word v 4-8) 8) :
    ∃ u, (block 6 Fn.memchr.b6 v m).blockStep image =
      .next (block 11 Fn.memchr.b11 u (memStore m (word v 4-8) (word v 3))) ∧ Prepared v u := by
  refine ⟨?_,?edge,?_⟩
  case edge =>
    rw [Thread.blockStep_enter lookup,Fn.memchr.b6_eval]
    dsimp only
    unfold word at guard
    rw [ite_eq_left guard]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.memchr.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    rfl
  exact ⟨BitVec.setWidth_eq _,rfl,rfl,rfl,rfl,rfl,rfl,BitVec.setWidth_eq _,rfl,BitVec.setWidth_eq _,rfl,
    BitVec.setWidth_eq _,BitVec.setWidth_eq _,BitVec.setWidth_eq _⟩

theorem pushWords {c : Call} {p n d b v} (ok : Scratch c) (live : Head c v p n b)
    (span : Span c.mem p n d b) (bound : n < 2^64) (aln : aligned p)
    (apart : ∀ i ≤ d, i < n → Apart c.mem (p+BitVec.ofNat 64 i) 1 (c.rsp-8) 8) :
    ∃ o, ExecWithin image (7*d+31) (block 6 Fn.memchr.b6 v c.mem) o ∧ Found c p n d o := by
  obtain ⟨bx,sp,bp,r12,r13,r14,r15,ctrl⟩ := live.keep
  have sp' : Value.get 64 v[4] = c.rsp := congrArg (Value.get 64) sp
  have bx' : Value.get 64 v[3] = word c.args 3 := congrArg (Value.get 64) bx
  have guard : Writable image.code c.mem (Value.get 64 v[4]-8) 8 := by rw [image_code,sp']; exact ok.write
  have store : memStore c.mem (Value.get 64 v[4]-8) (Value.get 64 v[3]) = spilled c := by rw [sp',bx']; rfl
  obtain ⟨u,start,st⟩ := prepare v c.mem guard
  change memStore c.mem (word v 4-8) (word v 3) = spilled c at store
  rw [store] at start
  have ready : Words c p n b u := by
    refine ⟨⟨st.sp.trans (congrArg (·-8) sp'),congrArg (Value.get 64) (st.bp.trans bp),
      congrArg (Value.get 64) (st.r12.trans r12),congrArg (Value.get 64) (st.r13.trans r13),
      congrArg (Value.get 64) (st.r14.trans r14),congrArg (Value.get 64) (st.r15.trans r15),
      st.ctrl.trans ctrl⟩,?_,st.ptr.trans live.ptr,?_,?_,st.low,?_,st.high⟩
    · rw [st.ax,live.len,live.ptr,maskedLen n bound]; rfl
    · rw [st.last,live.ptr,live.len]
    · rw [st.needle,live.needle]
    · rw [st.rep,live.needle,signByte]; rfl
  obtain ⟨o,ex,ret,mem,val⟩ := words c ok b d n p u (span.scratch _ apart) bound aln ready
  exact ⟨o,((StepsLe.blockAt lookup start (by decide : max 1 (Fn.memchr.counts 6).length ≤ 11)).exec ex).mono (by omega),
    ret,Or.inr mem,val⟩

end ProvableZdr.Llama2c.Memchr
