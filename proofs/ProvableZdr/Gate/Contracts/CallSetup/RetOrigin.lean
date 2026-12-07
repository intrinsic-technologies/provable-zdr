import ProvableZdr.Gate.Contracts.CallSetup.ContinuationCut
import ProvableZdr.Gate.Contracts.CallSetup.FrameInterval
import ProvableZdr.Gate.Contracts.CallSetup.PathInterior

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

private def locatesCaller (row : GateCallSite) : Bool :=
  previousStart (BitVec.add row.pc (BitVec.ofNat 64 row.form.length)).toNat == some row.pc.toNat

set_option maxRecDepth 8192 in
private theorem allCallers : gateCallSites.all locatesCaller = true := by decide +kernel

/-- The previous instruction in release text at a live frame's continuation
is uniquely the actual archived CALL that created this frame. This covers
all 165 measured CALLs, including the three-byte and six-byte encodings. -/
theorem frame_caller_pc {h f} (member : f ∈ callStack h) :
    previousStart f.continuation.toNat = some f.edge.before.RIP.toNat := by
  obtain ⟨_,_,_,_,_,len⟩ := callStack_origin member
  obtain ⟨row,listed,atRow,size⟩ := gateCallSite_of_length len
  have checked := List.all_eq_true.mp allCallers row listed
  simpa only [CallFrame.continuation,atRow,←size,locatesCaller,beq_iff_eq] using checked

/-- Invert an actual RET into the archived CALL identified by the landing
address. The return slot and RSP are observed at this RET. The archived CALL
and current RET may have arbitrary intervening edges, including child runs. -/
theorem ret_origin_of_slot {h s w i u es target f older}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3)
    (step : Engine.step P s (.run i) = .next u es) (landed : parentAt u target)
    (head : callStack h = f :: older) (saved : SlotSaved s f) (top : stackPtr s = f.slot) :
    ∃ pre body c j, h = pre ++ f.edge :: body ∧ callStack pre = older ∧ FrameInterval body [] ∧ Invariant installed pre f.edge.before c ∧
      f.edge.decision = .run j ∧ Control.selected f.edge.before ∧ Ordinary pid1 f.edge.before j f.edge.after ∧
      previousStart target.toNat = some f.edge.before.RIP.toNat ∧
      memLoad f.edge.after.external f.slot 64 = target ∧ Readable s.external (stackPtr s) 8 ∧
      stackTop s = target ∧ stackPtr u = stackPtr f.edge.before := by
  obtain ⟨ip,sp,ext⟩ := gate_ret_step inv.endpoint.refined.machine sel lo hi opcode step
  have act : Control.selected u := by simpa only [Control.selected,ext] using sel
  obtain ⟨ctx,seen,pc⟩ := landed
  cases Option.some.inj ((Control.activeContext act.1 act.2).symm.trans seen)
  change u.RIP = target at pc
  have word : stackTop s = target := ip.symm.trans pc
  have cont : f.continuation = target := (saved.stackTop_eq sel top).symm.trans word
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  obtain ⟨_,j,decision,selected,ordinary,_⟩ := callStack_origin member
  obtain ⟨pre,body,split,_,depth,interval⟩ := callStack_interval (above := []) head
  obtain ⟨c,src⟩ := inv.prefix pre.length f.edge (by rw [split]; simp)
  have arch : Invariant installed pre f.edge.before c := by simpa [split] using src
  refine ⟨pre,body,c,j,split,depth,interval,arch,decision,selected,ordinary,cont ▸ frame_caller_pc member,
    (live_frame_pushed_word inv member).2.2.1.trans cont,(reached_gate_ret_readable inv.endpoint.refined.machine sel lo hi opcode i).1,word,?_⟩
  rw [sp,top]
  exact BitVec.sub_add_cancel _ _

/-- Reverse CALL positions at getrandom, fork and the two cleanup RETs.
The WEIGHTS address doubles as the saved return address of the panic CALL. -/
theorem wrapper_previous_calls :
    previousStart 0x401458 = some 0x401453 ∧ previousStart 0x4037aa = some 0x4037a5 ∧
    previousStart 0x40008f = some 0x40008a ∧ previousStart 0x400094 = some 0x40008f ∧
    previousStart 0x40133a = some 0x401335 := by decide +kernel

end ProvableZdr.Gate.Proof.CallSetup
