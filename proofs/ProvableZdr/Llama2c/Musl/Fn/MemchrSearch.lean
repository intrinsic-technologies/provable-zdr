import ProvableZdr.Llama2c.Musl.Fn.MemchrWords

/-! The bounded entry-to-return contract for the full-image memchr. -/

namespace ProvableZdr.Llama2c.Memchr
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem foundHead {c : Call} {v p n b} (ret : c.Returnable) (live : Head c v p n b)
    (pos : 0 < n) (bound : n < 2^64) (rd : Readable c.mem p 1) (value : memLoad c.mem p 8 = b) :
    ∃ o, ExecWithin image 8 (block 9 Fn.memchr.b9 v c.mem) o ∧ Found c p n 0 o := by
  have from9 : ∃ w, (block 9 Fn.memchr.b9 v c.mem).blockStep image =
      .next (block 20 Fn.memchr.b20 w c.mem) ∧ Head c w p n b ∧ word w 0 = p := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b9_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩,live.ptr⟩
  obtain ⟨w,from9,st,ax⟩ := from9
  have from20 : ∃ u, (block 20 Fn.memchr.b20 w c.mem).blockStep image =
      .next (block 21 Fn.memchr.b21 u c.mem) ∧ Head c u p n b ∧ word u 0 = p := by
    have nz : Value.get 64 w[2] ≠ 0 := by change word w 2 ≠ 0; rw [st.len]; exact nonzeroLen pos bound
    rw [Thread.blockStep_enter lookup,Fn.memchr.b20_eval]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,nz,↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨st.keep.trans (Keep.refl _),st.ptr,st.len,st.needle⟩,ax⟩
  obtain ⟨u,from20,su,ax⟩ := from20
  have from21 : ∃ y, (block 21 Fn.memchr.b21 u c.mem).blockStep image =
      .next (block 22 Fn.memchr.b22 y c.mem) ∧ Keep c.args y ∧ word y 0 = p := by
    have needle := su.needle
    rw [Thread.blockStep_enter lookup,Fn.memchr.b21_eval]
    unfold word at ax needle
    rw [ax,needle,ite_eq_left rd,value]
    simp only [cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,su.keep.trans (Keep.refl _),ax⟩
  obtain ⟨y,from21,ky,ay⟩ := from21
  have read : Readable c.mem (Value.get 64 y[4]) 8 := ky.2.1 ▸ ret.1
  have low : (memLoad c.mem (Value.get 64 y[4]) 64).toNat < Memory.userLimit := ky.2.1 ▸ ret.2
  have done_ : ∃ o, (block 22 Fn.memchr.b22 y c.mem).blockStep image = .done o ∧ Found c p n 0 o := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b22_eval,ite_eq_left (And.intro read low)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,(leaf_returns ky rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1,Or.inl rfl,by change word y 0 = answer p n 0; simpa [answer,pos] using ay⟩
  obtain ⟨o,done_,post⟩ := done_
  exact ⟨o,(((StepsLe.blockAt lookup from9 (by decide : max 1 (Fn.memchr.counts 9).length ≤ 2)).trans
    (StepsLe.blockAt lookup from20 (by decide : max 1 (Fn.memchr.counts 20).length ≤ 2))).trans
    (StepsLe.blockAt lookup from21 (by decide : max 1 (Fn.memchr.counts 21).length ≤ 3))).exec
    (ExecWithin.doneAt lookup done_ (by decide : (Fn.memchr.counts 22).length ≤ 1)),post⟩

private theorem compare4 {c : Call} {v p n b} (live : Head c v p n b) (rd : Readable c.mem p 1) :
    ∃ u, (block 4 Fn.memchr.b4 v c.mem).blockStep image = .next
      (if memLoad c.mem p 8 = b then block 5 Fn.memchr.b5 u c.mem else block 1 Fn.memchr.b1 u c.mem) ∧
      Head c u p n b := by
  have ptr := live.ptr
  have needle := live.needle
  unfold word at ptr needle
  rw [Thread.blockStep_enter lookup,Fn.memchr.b4_eval,ptr,needle,ite_eq_left rd]
  by_cases hit : memLoad c.mem p 8 = b
  · simp only [hit,cmpSpec_ZF,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩
  · simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr (different32 hit),Bool.not_false,hit,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩

private theorem compare5 {c : Call} {v p n b} (live : Head c v p n b) (rd : Readable c.mem p 1) :
    ∃ u, (block 5 Fn.memchr.b5 v c.mem).blockStep image = .next
      (if memLoad c.mem p 8 = b then block 9 Fn.memchr.b9 u c.mem else block 6 Fn.memchr.b6 u c.mem) ∧
      Head c u p n b := by
  have ptr := live.ptr
  have needle := live.needle
  unfold word at ptr needle
  rw [Thread.blockStep_enter lookup,Fn.memchr.b5_eval,ptr,needle,ite_eq_left rd]
  by_cases hit : memLoad c.mem p 8 = b
  · simp only [hit,cmpSpec_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩
  · simp only [cmpSpec_ZF,beq_eq_false_iff_ne.mpr (different32 hit),Bool.false_eq_true,hit,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩

private theorem positive7 {c : Call} {v p n b} (live : Head c v p n b) (pos : 0 < n) (bound : n < 2^64) :
    ∃ u, (block 7 Fn.memchr.b7 v c.mem).blockStep image = .next (block 5 Fn.memchr.b5 u c.mem) ∧ Head c u p n b := by
  have nz : Value.get 64 v[2] ≠ 0 := by change word v 2 ≠ 0; rw [live.len]; exact nonzeroLen pos bound
  rw [Thread.blockStep_enter lookup,Fn.memchr.b7_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr nz,Bool.not_false,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩

private theorem positive3 {c : Call} {v p n b} (live : Head c v p n b) (pos : 0 < n) (bound : n < 2^64) :
    ∃ u, (block 3 Fn.memchr.b3 v c.mem).blockStep image = .next (block 4 Fn.memchr.b4 u c.mem) ∧ Head c u p n b := by
  have nz : Value.get 64 v[2] ≠ 0 := by change word v 2 ≠ 0; rw [live.len]; exact nonzeroLen pos bound
  rw [Thread.blockStep_enter lookup,Fn.memchr.b3_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr nz,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩

private theorem from5 {c : Call} {p n d b v} (room : SearchRoom c p n d) (live : Head c v p n b)
    (span : Span c.mem p n d b) (bound : n < 2^64) (pos : 0 < n) (mayScan : d > 0 → aligned p) :
    ∃ o, ExecWithin image (7*d+34) (block 5 Fn.memchr.b5 v c.mem) o ∧ Found c p n d o := by
  have rd : Readable c.mem p 1 := by simpa using span.byte 0 (by omega) pos
  obtain ⟨u,step,st⟩ := compare5 live rd
  have first := StepsLe.blockAt lookup step (by decide : max 1 (Fn.memchr.counts 5).length ≤ 3)
  cases d with
  | zero =>
    have val : memLoad c.mem p 8 = b := by simpa using span.hit pos
    rw [ite_eq_left val] at first
    obtain ⟨o,ex,post⟩ := foundHead room.ret st pos bound rd val
    exact ⟨o,(first.exec ex).mono (by decide),post⟩
  | succ d =>
    have miss : memLoad c.mem p 8 ≠ b := by simpa using span.skip 0 (by omega)
    rw [ite_eq_right miss] at first
    obtain ⟨ok,separate⟩ := room.push 0 (by omega) (by simpa using mayScan (by omega))
    obtain ⟨o,ex,post⟩ := pushWords ok st span bound (mayScan (by omega)) (fun i => separate i (Nat.zero_le i))
    exact ⟨o,(first.exec ex).mono (by omega),post⟩

private theorem headLoop (c : Call) (b : BitVec 8) (n d : Nat) (p : Ptr) (v : Regs)
    (live : Head c v p n b) (span : Span c.mem p n d b) (bound : n < 2^64)
    (room : SearchRoom c p n d) :
    ∃ o, ExecWithin image (9*d+50) (block 2 Fn.memchr.b2 v c.mem) o ∧ Found c p n d o := by
  induction d using Nat.strongRecOn generalizing p n v with
  | ind d ih =>
    have cond : ∃ u, (block 2 Fn.memchr.b2 v c.mem).blockStep image = .next
        (if aligned p then block 7 Fn.memchr.b7 u c.mem else block 3 Fn.memchr.b3 u c.mem) ∧ Head c u p n b := by
      have ptr := live.ptr; unfold word at ptr
      rw [Thread.blockStep_enter lookup,Fn.memchr.b2_eval,ptr]
      simp only [Refine.testFlags_ZF,beq_iff_eq,aligned]
      split <;> simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some] <;>
        exact ⟨_,rfl,⟨live.keep.trans (Keep.refl _),live.ptr,live.len,live.needle⟩⟩
    obtain ⟨u,cond,st⟩ := cond
    have first := StepsLe.blockAt lookup cond (by decide : max 1 (Fn.memchr.counts 2).length ≤ 2)
    have lim := span.limit
    by_cases empty : n = 0
    · subst n
      have dz : d = 0 := by omega
      subst d
      have ex : ∃ o, ExecWithin image 4 (if aligned p then block 7 Fn.memchr.b7 u c.mem else block 3 Fn.memchr.b3 u c.mem) o ∧ emptySpec.post c o := by
        split
        · exact aligned_nil c u room.ret st.keep st.len
        · exact unaligned_nil c u room.ret st.keep st.len
      obtain ⟨o,ex,ret,mem,val⟩ := ex
      exact ⟨o,(first.exec ex).mono (by decide),ret,Or.inl mem,by simpa [answer] using val⟩
    · have pos : 0 < n := by omega
      by_cases aln : aligned p
      · rw [ite_eq_left aln] at first
        obtain ⟨w,next,sw⟩ := positive7 st pos bound
        obtain ⟨o,ex,post⟩ := from5 room sw span bound pos (fun _ => aln)
        exact ⟨o,((first.trans (StepsLe.blockAt lookup next (by decide : max 1 (Fn.memchr.counts 7).length ≤ 3))).exec ex).mono (by omega),post⟩
      · rw [ite_eq_right aln] at first
        obtain ⟨w,next,sw⟩ := positive3 st pos bound
        have rd : Readable c.mem p 1 := by simpa using span.byte 0 (by omega) pos
        obtain ⟨y,cmp,sy⟩ := compare4 sw rd
        have visited := (first.trans (StepsLe.blockAt lookup next (by decide : max 1 (Fn.memchr.counts 3).length ≤ 2))).trans
          (StepsLe.blockAt lookup cmp (by decide : max 1 (Fn.memchr.counts 4).length ≤ 3))
        by_cases already : d = 0
        · subst d
          have val : memLoad c.mem p 8 = b := by simpa using span.hit pos
          rw [ite_eq_left val] at visited
          obtain ⟨o,ex,post⟩ := from5 room sy span bound pos (by omega)
          exact ⟨o,(visited.exec ex).mono (by decide),post⟩
        · have miss : memLoad c.mem p 8 ≠ b := by simpa using span.skip 0 (by omega)
          rw [ite_eq_right miss] at visited
          have advance : ∃ z, (block 1 Fn.memchr.b1 y c.mem).blockStep image =
              .next (block 2 Fn.memchr.b2 z c.mem) ∧ Head c z (p+1) (n-1) b := by
            rw [Thread.blockStep_enter lookup,Fn.memchr.b1_eval]
            simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
            refine ⟨_,rfl,⟨sy.keep.trans (Keep.refl _),congrArg (·+1) sy.ptr,?_,sy.needle⟩⟩
            change word y 2-1 = _
            rw [sy.len]; have eq : n = (n-1)+1 := by omega
            conv => lhs; rw [eq,BitVec.ofNat_add]
            bv_omega
          obtain ⟨z,advance,sz⟩ := advance
          obtain ⟨o,ex,ret,mem,val⟩ := ih (d-1) (by omega) (n-1) (p+1) z sz (span.advance (step:=1) (by omega)) (by omega) (room.advance (step:=1) (by omega))
          have path := visited.trans (StepsLe.blockAt lookup advance (by decide : max 1 (Fn.memchr.counts 1).length ≤ 2))
          exact ⟨o,(path.exec ex).mono (by omega),ret,mem,val.trans (answer_advance p lim (step:=1) (by omega))⟩

/-- The first matching offset, or the unsigned count when the needle is absent. -/
structure SearchCall extends Call where
  stop : Nat

def SearchCall.count (c : SearchCall) := (word c.args 2).toNat
def SearchCall.byte (c : SearchCall) := (word c.args 6).setWidth 8

def searchSpec : FnSpec KernelData where
  Ctx := SearchCall
  pre c v m := c.Holds v m ∧ Span m (word v 7) c.count c.stop c.byte ∧
    SearchRoom c.toCall (word v 7) c.count c.stop
  post c o := c.Returns o ∧ (o.store = c.mem ∨ o.store = spilled c.toCall) ∧
    word o.values 0 = answer (word c.args 7) c.count c.stop

/-- Entry to return for any count, starting alignment, and int argument. The
only possible memory change is the saved RBX word below the original RSP. -/
theorem search_within : SatisfiesWithin image "memchr" searchSpec (fun c => 9*c.stop+53) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,span,room⟩
  let entry := block 0 Fn.memchr.b0 c.args c.mem
  have entered : Thread.enterFn image "memchr" c.args c.mem [] = some entry := by rw [Thread.enterFn_of_func lookup]; rfl
  have step : ∃ u, entry.blockStep image = .next (block 2 Fn.memchr.b2 u c.mem) ∧
      Head c.toCall u (word c.args 7) c.count c.byte := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b0_eval]
    simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup,
        Fn.memchr.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨Keep.refl _,rfl,?_,?_⟩⟩
    · change word c.args 2 = BitVec.ofNat 64 (word c.args 2).toNat
      simp
    · change ((c.byte.setWidth 64).setWidth 32) = c.byte.setWidth 32
      simp
  obtain ⟨u,step,ready⟩ := step
  obtain ⟨o,ex,post⟩ := headLoop c.toCall c.byte c.count c.stop (word c.args 7) u ready span (BitVec.isLt _) room
  exact ⟨entry,o,entered,((StepsLe.blockAt lookup step (by decide : max 1 (Fn.memchr.counts 0).length ≤ 3)).exec ex).mono (by change 3+(9*c.stop+50) ≤ 9*c.stop+53; omega),post⟩

end ProvableZdr.Llama2c.Memchr
