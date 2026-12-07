import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Rows.F400400
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F4011a0P10

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

private def waitBlocks : List (Nat × List Census.Prov.Instruction) := [
  (0x400446,[⟨0x40043e,0x400443,.rsi,.stack 4⟩,⟨0x400443,0x400446,.rdi,.copy .r14⟩]),
  (0x400643,[⟨0x40063b,0x400640,.rsi,.stack 0x18⟩,⟨0x400640,0x400643,.rdi,.copy .rbx⟩]),
  (0x403895,[⟨0x40388a,0x403892,.rsi,.stack 0x1e0⟩,⟨0x403892,0x403895,.rdi,.copy .r13⟩]),
  (0x4039c2,[⟨0x4039b7,0x4039bf,.rsi,.stack 0x1e0⟩,⟨0x4039bf,0x4039c2,.rdi,.copy .r15⟩])]

private theorem certified {b} (block : b ∈ waitBlocks) : ∀ op ∈ b.2, op.Certified := by
  intro op mem
  simp only [waitBlocks,List.mem_cons,List.not_mem_nil,or_false] at block
  rcases block with rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rcases mem with rfl | rfl
  · exact ⟨assignGate F400400.row40043e .rsi (.stack 4) (fun _ _ _ eff => eff.writes),F400400.step40043e⟩
  · exact ⟨assignGate F400400.row400443 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes),F400400.step400443⟩
  · exact ⟨assignGate F4005f0.row40063b .rsi (.stack 0x18) (fun _ _ _ eff => eff.writes),F4005f0.step40063b⟩
  · exact ⟨assignGate F4005f0.row400640 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes),F4005f0.step400640⟩
  · exact ⟨assignFast F4011a0P10.row40388a .rsi (.stack 0x1e0) (fun _ _ _ eff => eff.writes),F4011a0P10.step40388a⟩
  · exact ⟨assignFast F4011a0P10.row403892 .rdi (.copy .r13) (fun _ _ _ eff => eff.writes),F4011a0P10.step403892⟩
  · exact ⟨assignFast F4011a0P10.row4039b7 .rsi (.stack 0x1e0) (fun _ _ _ eff => eff.writes),F4011a0P10.step4039b7⟩
  · exact ⟨assignFast F4011a0P10.row4039bf .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F4011a0P10.step4039bf⟩

def waitOffset (pc : Nat) := if pc = 0x400446 then 4 else if pc = 0x400643 then 0x18 else 0x1e0

private theorem path : ∀ b ∈ waitBlocks, ProtectedSetup b := by decide +kernel

private theorem offsets : ∀ b ∈ waitBlocks,
    let rs := b.2.foldl (fun rs op => op.apply rs) OperandValue.input
    rs .rsi = .offset (.input .rsp) (waitOffset b.1) ∧ rs .rsp = .input .rsp := by decide +kernel

/-- Every measured wait4 status pointer names a local in the actual calling
frame. Its offset is chosen by the source of the top frame's CALL. -/
theorem waitStatus_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400270) :
    ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ gateDirectSources 0x400260 ∧
      (Engine.syscallArguments (ThreadContext.capture s)).arg2 =
        f.edge.before.regValue .rsp + BitVec.ofNat 64 (waitOffset f.edge.before.RIP.toNat) := by
  let wrapper := (0x400270,Wrappers.pre400270)
  obtain ⟨start,⟨f,head,_,site,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  have allSites : gateDirectSources (wrapperEntryPC wrapper).toNat = waitBlocks.map Prod.fst := by decide +kernel
  have hit := allSites ▸ site
  obtain ⟨b,listed,ip⟩ := List.mem_map.mp hit
  obtain ⟨pre,v,prior,earlier,archive,sel⟩ := callerArchive inv past machines (List.mem_of_head? head)
  obtain ⟨_,_,entrance,_,_,regs⟩ := registersFromSetup (path _ listed) (certified listed) prior earlier archive sel ip.symm
  have si := regs .rsi
  have sp := regs .rsp
  rw [(offsets _ listed).1] at si
  rw [(offsets _ listed).2] at sp
  change f.edge.before.regValue .rsi = entrance.get .rsp + BitVec.ofNat 64 (waitOffset b.1) at si
  change f.edge.before.regValue .rsp = entrance.get .rsp at sp
  rw [← sp,ip] at si
  exact ⟨f,head,site,(values .rsi).trans ((keep .rsi (by decide)).trans si)⟩

end ProvableZdr.Gate.Proof.Pid1Prov
