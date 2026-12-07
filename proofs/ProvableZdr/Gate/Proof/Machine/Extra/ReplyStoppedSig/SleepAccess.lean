import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.SleepRequests
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.SleepClock
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInput

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs Contracts.Reply CallSetup Census Census.Prov
open Sub.Kept KfSigkill

theorem nanosleepReadAccess {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (number : Engine.syscallNumber call.entry.context = 230) :
    VM.AccessOk s.external .read (Engine.syscallArguments call.entry.context).arg3.toNat 16 := by
  obtain ⟨selected,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨pre,e,tail,span⟩ := entry_interval inv.reached (entry := call.entry) ⟨_,found,.inl phase⟩
  obtain ⟨v,snapshot⟩ := inv.prefix pre.length e (by simp [span.split])
  have prior : Invariant installed pre e.before v := by simpa [span.split] using snapshot
  have sx := src_prefix src span.split
  obtain ⟨site,ret,regs,_⟩ := src.machine.pid1Ctx.pending found phase
  have siteEq : site = 0x400349 := by
    have row := regs.row
    rw [number] at row
    exact BitVec.toNat_inj.mp ((by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 230 → x.1 = 0x400349) _ row rfl)
  obtain ⟨ip,record,origin⟩ := span.issuedSaved prior sx.machine
  obtain ⟨inputs,run,on,pc⟩ := parentInstruction_source record
  have atSleep := pc.trans (((BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)).trans siteEq)
  obtain ⟨actual,en,row,issuedPhase,issued,_⟩ := stepSpec_of_syscall (pc := 0x400349) (by decide +kernel)
    prior on atSleep (run ▸ span.step)
  obtain ⟨t,hit,pending | ⟨_,blocked⟩⟩ := span.after
  all_goals cases Option.some.inj (row.symm.trans hit)
  · cases Task.Phase.syscall.inj (issuedPhase.symm.trans pending)
    have cp : CryptoParts pre e.before := ⟨parts_of_src sx,fun cut => parts_of_src (src_prefix sx cut),sx.extra.transfers⟩
    let addr := (Engine.syscallArguments call.entry.context).arg3
    have bounded : 0x408000 ≤ addr.toNat ∧ addr.toNat + 16 ≤ 0x554728 := by
      dsimp only [addr]
      rw [issued.arguments]
      change 0x408000 ≤ (e.before.regValue .rdx).toNat ∧ (e.before.regValue .rdx).toNat + 16 ≤ _
      rcases nanosleepRequestAtIssue prior cp on atSleep with a | a | a <;> rw [a] <;> decide
    apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
    constructor
    · unfold LinuxUserProofs.Memory.userLimit
      change addr.toNat + 16 ≤ _
      omega
    · intro j hj
      let bss : Loader.LoadSegment := ⟨6,0,0x408000,0,0x14c728,4096⟩
      have mem : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have off : addr.toNat+j-0x408000 < bss.memsz := by change _ < 0x14c728; omega
      have machine := inv.endpoint.refined.machine
      obtain ⟨space,mp,bp,vm,mapped,back,perms,_,_⟩ := machine.images.segment mem off
      have eqAddr : bss.vaddr + (addr.toNat+j-0x408000) = addr.toNat+j := by change 0x408000 + _ = _; omega
      rw [eqAddr] at mapped
      have wr : mp.permissions.write = true := by rw [perms]; simp [bss,Loader.LoadSegment.permissions,Loader.PF_W]
      have anon := machine.privateWrites.anonymous space vm _ mp mapped wr
      refine ⟨mp,?_,?_⟩
      · simpa [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,selected,found,
          machine.images.taskSpace _ found,vm] using mapped
      · simp [AddressSpace.Mapping.pagePermissions,back,anon,perms,bss,Loader.LoadSegment.permissions,
          Platform.access,AddressSpace.Permissions.allows,Loader.PF_R,Loader.PF_W,Loader.PF_X]
  · rw [issuedPhase] at blocked; cases blocked

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
