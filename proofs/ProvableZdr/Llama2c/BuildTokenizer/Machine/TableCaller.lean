import ProvableZdr.Llama2c.BuildTokenizer.BuildMainTables
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition.CallLegs Mallocng Build

/-- Both allocators have the same stack depth and live callee-saved
    registers at entry, even though RDI and the saved return PC differ. -/
structure TableCaller (caller outer : Call) (w : Regs) (tp : BitVec 64) : Prop where
  object : word w 5 = caller.rsp-600
  path : word w 3 = word outer.args 6
  sp : word w 4 = caller.rsp-1056
  bytes : word w 13 = 128000
  count : word w 15 = 32000
  fs : word w 53 = tp

theorem TableCaller.vocab {caller v m E H tp keep below above c w}
    (start : MainHeap caller v m E H tp keep below above) (passed : Entered v m c) (args : TableArgs c w) :
    TableCaller caller c w tp := by
  obtain ⟨a,_⟩ := passed
  refine ⟨?_,args.path,?_,args.scoreBytes,args.vocabSize,?_⟩
  · rw [args.object,a.obj,start.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  · rw [args.sp,a.stack,start.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  · exact (congrArg Prod.fst (args.controls.trans a.controls)).trans start.fs

theorem TableCaller.scores {caller c v tp m w} (regs : AtScores caller c v tp)
    (args : Allocation.scores.args ⟨v,m⟩ w) : TableCaller caller c w tp := by
  obtain ⟨_,sp,saved⟩ := args
  have keep (i : Nat) (hi : i < Reg.count) (other : i ∉ ([4,7] : List Nat)) :
      word w i hi = word v i hi := congrArg (Value.get 64) (saved.get i hi other)
  refine ⟨(keep 5 (by decide) (by decide)).trans regs.object,(keep 3 (by decide) (by decide)).trans regs.path,
    ?_,(keep 13 (by decide) (by decide)).trans regs.bytes,(keep 15 (by decide) (by decide)).trans regs.count,
    (keep 53 (by decide) (by decide)).trans regs.fs⟩
  rw [sp]; unfold slot; rw [regs.stack]; bv_omega

/-- At the physical first RET, the register portion of the native post
    suffices for both builder blocks. The entry store may have been retimed. -/
theorem TableCaller.returned {caller outer hc o J} (args : TableCaller caller outer hc.call.args hc.tp)
    (post : HeapPost hc o J) : AtScores caller outer o.values hc.tp := by
  obtain ⟨bx,bp,_,r13,_,r15,ctrl⟩ := post.returns.2.2
  refine ⟨bp.trans args.object,bx.trans args.path,?_,r13.trans args.bytes,r15.trans args.count,
    (congrArg Prod.fst ctrl).trans args.fs,post.df⟩
  have stack := post.returns.2.1
  change word o.values 4 = word hc.call.args 4+8 at stack
  rw [stack,args.sp]; bv_omega

/-- A sequence of accepted expiries leaves the caller's native heap window
    available at the store from which the wrapper actually starts. -/
theorem tableHeapAfterTimers {m k E H tp keep root below above}
    (h : Calls.HeapHere E H tp keep m root below above) (times : TimersExpired m k) :
    Calls.HeapHere E H tp keep k root below above := by
  induction times with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih (heapHereAfterExpiry h ..)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
