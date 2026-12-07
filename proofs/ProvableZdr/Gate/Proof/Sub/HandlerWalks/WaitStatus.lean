import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status
import ProvableZdr.Gate.Proof.SegmentLayout

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open Contracts.Reply Contracts.Wire CallSetup Census Census.Prov Pid1OpenSites.Launch

/-- All four status bytes are in PID 1's fixed writable ELF segment. -/
def StatusInBss (addr : BitVec 64) : Prop := 0x408000 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x408000 + 0x14c728

private theorem status_at_issue {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (archive : FrameArchive h) (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    StatusInBss (Engine.syscallArguments (ThreadContext.capture s)).arg2 := by
  obtain ⟨f,top,call,addr⟩ := Pid1Prov.waitStatus_of_table inv past machines on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260,
      p = 0x400446 ∨ p = 0x400643 ∨ p ∈ [0x403895,0x4039c2] := by decide +kernel
  unfold StatusInBss
  rcases sites _ call with helper | cleanup | direct
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,sp⟩ := requestCallerFrames inv past archive top
      (by rw [helper]; decide) (by rw [helper]; decide) (by rw [helper]; decide +kernel)
    rw [addr,sp,helper]; decide
  · obtain ⟨_,_,_,_,sp⟩ := cleanupCallerFrames inv past archive top
      (by rw [cleanup]; decide) (by rw [cleanup]; decide) (by rw [cleanup]; decide +kernel)
    rw [addr,sp,cleanup]; decide
  · obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? top)
    have bounds : ∀ ip ∈ [0x403895,0x4039c2], 0x4011b1 ≤ ip ∧ ip ≤ 0x4057e4 ∧
        Pid1Prov.waitOffset ip = 0x1e0 := by decide +kernel
    obtain ⟨lo,hi,off⟩ := bounds _ direct
    have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
    have stack : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp sp
    rw [addr,stack,off]; decide

theorem wait_status_address {h s w task en} (inv : Invariant installed h s w) (mi : MachineInv s)
    (saved : SavedCall h s task en 61) (archive : FrameArchive h) (past : PriorTransfers h) :
    StatusInBss (Engine.syscallArguments en.context).arg2 :=
  Extra.KernelStop.wait4_saved_arguments inv mi archive past ⟨task,saved.found,saved.saved⟩
    (BitVec.eq_of_toNat_eq saved.number) (fun args => StatusInBss args.arg2)
    (fun source history frames machines on pc _ => status_at_issue source history frames machines on pc)

/-- The post-edge image maps the full status local. Its actual four observed bytes may depend
on the child and on the kernel's copy-out. -/
theorem wait_status_memory {h s addr task} (layout : Control.ImageLayout h s)
    (found : s.external.task? pid1 = some task) (bounds : StatusInBss addr) :
    ∃ bytes, memory s pid1 addr.toNat 4 = some bytes := by
  obtain ⟨lo,hi⟩ := bounds
  let bss : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  obtain ⟨_,_,_,space,_,vm,_⟩ := layout.source
  have mapped : s.external.space? task.space = some space := layout.taskSpace task found ▸ vm
  suffices ∃ bytes, memory s pid1 addr.toNat 4 = some bytes ∧ bytes.size = 4 by
    obtain ⟨bs,ok,_⟩ := this
    exact ⟨bs,ok⟩
  apply memory_of_readable_pages found mapped
  intro i small
  have off : addr.toNat + i - 0x408000 < bss.memsz := by change _ < 0x14c728; omega
  obtain ⟨sp,m,page,atSp,atPage,back,perms,_⟩ := layout.segment member off
  cases Option.some.inj (atSp.symm.trans vm)
  rw [show bss.vaddr + (addr.toNat + i - 0x408000) = addr.toNat + i by change 0x408000 + _ = _; omega] at atPage
  refine ⟨by change decide (_ < 2^47 - 4096) = true; exact decide_eq_true (by omega),?_⟩
  change space.mapping? ((addr.toNat+i)/BackingStore.pageSize) = some m at atPage
  simp only [ReadablePage,atPage,Option.any_some,back,Option.isSome_some,Bool.and_true,perms]
  simp [bss,Loader.LoadSegment.permissions,AddressSpace.Permissions.allows,Loader.PF_R,Loader.PF_W,Loader.PF_X]

/-- The status address saved by the measured wrapper stays readable in the successor, whether
the parent is running, parked, or blocked. -/
theorem wait_status_at {h w s d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (call : (Edge.mk s d u es).call = some c) (who : c.tid = pid1)
    (nr : c.nr = 61) (archive : FrameArchive h) (past : PriorTransfers h)
    (layout : Control.ImageLayout (h ++ [⟨s,d,u,es⟩]) u) (init : Pid1ProcessFacts u.external) :
    ∃ bs, memory u pid1 c.args.arg2.toNat 4 = some bs := by
  obtain ⟨_,_,saved,args,_⟩ := saved_of_call site call who
  obtain ⟨task,found,_⟩ := init.task
  exact wait_status_memory layout found (args ▸ wait_status_address inv mi (nr ▸ saved) archive past)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
