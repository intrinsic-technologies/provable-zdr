import ProvableZdr.Gate.Proof.Sub.Pid1Table.HeartbeatWriteSource
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunWeightsFd
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunWriteRows
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LedgerRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteChild
import ProvableZdr.Gate.Census.Prov.WrapperCaller

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude Census Census.Prov CallSetup
open Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites

private def writeCallers : List Nat := gateDirectSources 0x400160

private def writeWrapper (caller : Nat) : Row where
  anchors := [Span.at caller]
  live := [⟨0x400160,0x40016e,[caller]⟩]
  regs := [.rdi]

private def writeCheck (caller : Nat) : Bool :=
  let r := writeWrapper caller
  r.closed && fdSafe (r.live ++ r.anchors) && (regsAt caller == some [.rsp])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem write_checked : writeCallers.all writeCheck = true := by decide +kernel

/-- All nine direct CALLs preserve RDI. The raw wrapper changes neither RDI
nor the PID-1 ledger before it issues the syscall. -/
theorem write_caller_source {p h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40016e) (listed : p ∈ gateDirectSources 0x400160)
    (chain : [p] <+: callSites h) :
    ∃ g t v, Invariant installed g t v ∧ SourceFacts g t ∧ Control.selected t ∧
      t.RIP.toNat = p ∧ s.regValue .rdi = t.regValue .rdi ∧ pid1FdLedger h = pid1FdLedger g := by
  have chk := List.all_eq_true.mp write_checked p listed
  simp only [writeCheck,Bool.and_eq_true,beq_iff_eq] at chk
  have live : ∃ q ∈ (writeWrapper p).live, onSpan h (ThreadContext.capture s) q :=
    ⟨_,List.mem_singleton_self _,by change 0x400160 ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ 0x40016e; rw [pc]; decide,chain⟩
  obtain ⟨g,e,_,v,_,_,before,old,on,ran,⟨q,mem,lo,hi,_⟩,regs,ledger,_⟩ :=
    ledgerRow_anchor chk.1.1 chk.1.2 ⟨rfl,rfl,rfl,rfl⟩ inv src (here_capture sel) live
  obtain rfl := List.mem_singleton.mp mem
  have cp : e.before.RIP.toNat = p := Nat.le_antisymm hi lo
  have same : s.regValue .rdi = e.after.regValue .rdi := regs .rdi (by simp [writeWrapper])
  exact ⟨g,_,v,before,old,on,cp,same.trans
    (regSpec_of_regsAt chk.2 before on cp ran .rdi (by decide)),ledger⟩

private theorem framed_slot (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP.toNat ∈ ReleasePC.frameWrites) :
    (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true := by
  have nonempty := Cleanup.history_nonempty_of_pc inv (fun eq => (by decide :
    (0x400000 : BitVec 64).toNat ∉ ReleasePC.frameWrites) (eq ▸ pc))
  obtain ⟨ch,_,_,_,_,send⟩ := (inv.endpoint.refined.wire nonempty).prepared on pc
  exact caller_slot_of_session frame inv src send.fd send.args.1

/-- The call-site proof receives the facts archived for the calling state. -/
def HeartbeatWriteFromSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = 0x40057f → HeartbeatWriteAt h s

/-- All nine measured write CALLs, using the boot heartbeat socket at its CALL. -/
theorem all_write_ledger_of_source (frame : Pid1FdsFrame) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc))
    (heartbeat : HeartbeatWriteFromSource)
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (ip : s.RIP = 0x40016e) : (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true := by
  let b := (0x40016e, Wrappers.pre40016e)
  obtain ⟨_,⟨f,head,len,listed,_,_⟩,_⟩ := callerAtIssue (b := b) (by decide +kernel) (by decide)
    inv src.extra.transfers src.prefixMachine on (by rw [ip]; rfl)
  change f.edge.before.RIP.toNat ∈ gateDirectSources 0x400160 at listed
  have chain : [f.edge.before.RIP.toNat] <+: callSites h := by
    cases st : callStack h with
    | nil => simp [st] at head
    | cons g rest =>
      have eq := Option.some.inj (by simpa [st] using head : some g = some f)
      subst g
      exact ⟨rest.map (fun f => f.edge.before.RIP.toNat),by simp [callSites,st]⟩
  obtain ⟨g,t,v,prior,old,sel,pc,arg,ledger⟩ := write_caller_source inv src on ip listed chain
  have sites : ∀ p ∈ writeCallers, p ∈ ReleasePC.frameWrites ∨ p = 0x40057f ∨
    p = 0x4031e9 ∨ p = 0x403379 ∨ p = 0x405dcd := by decide +kernel
  rcases sites _ listed with wire | hb | weights | stdin | status
  · rw [ledger,arg]
    exact framed_slot frame prior old sel (pc ▸ wire)
  · rw [ledger,arg]
    obtain ⟨fd,_,_,file,found,_⟩ := heartbeat prior old sel (pc.trans hb)
    rw [fd]
    exact occupied_in_ledger (agreesAt frame prior old) found
  · exact weights_write_ledger frame bss spill rep inv src on ip (weights ▸ chain)
  · apply stdin_write_ledger frame inv src on ip head
    have caller : f.edge.before.RIP = 0x403379 := BitVec.eq_of_toNat_eq stdin
    simp [CallFrame.continuation,caller,len]
  · exact (Pid1Entries.ModelFile.not_child_status prior old sel (pc.trans status)).elim

end ProvableZdr.Gate.Proof.Sub.Pid1Table
