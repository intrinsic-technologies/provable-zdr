import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Retry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenRetry

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

/-- Convert the child-space virtual-byte observations to the backing-page
invariant used across kernel retries. -/
theorem page_of_bytes {s : KernelState} {tid : Tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid)
    (bytes : Extra.taskBytes s tid pathAddress (pathBytes ++ [0])) : PathPage s.external call.task.space := by
  have found : s.external.task? tid = some call.task := TaskAt.lookup call.toTaskAt
  have first := bytes 0 (by decide)
  cases vm : s.external.space? call.task.space with
  | none =>
    simp only [Extra.taskByte,found,Option.bind_eq_bind,Option.bind_some] at first
    rw [vm] at first; cases first
  | some sp =>
    have byte (i : Fin 8) : sp.readByte? s.external.backing .read (pathAddress+i.val) =
        some ((pathBytes ++ [0])[i.val]) := by
      have below : AddressSpace.isUserAddress (pathAddress+i.val) = true := by
        exact (by decide : ∀ n : Fin 8, AddressSpace.isUserAddress (pathAddress+n.val) = true) i
      have obs := bytes i.val i.isLt
      simp only [Extra.taskByte,found,Option.bind_eq_bind,Option.bind_some] at obs
      rw [vm] at obs
      simpa only [Option.bind_some,below,↓reduceIte] using obs
    obtain ⟨pb,cell,_⟩ := backing_of_read (byte 0)
    change (sp.pages[0x407]?).bind (·.backing) = some pb at cell
    refine ⟨sp,pb,vm,cell,(mi.peerPages.2.peers tid call.task other found).2 sp vm _ _ cell,.inr ?_⟩
    intro i
    obtain ⟨actual,entry,value⟩ := backing_of_read (byte i)
    have p : (pathAddress+i.val)/BackingStore.pageSize = 0x407 := by change (0x407105+i.val)/4096 = _; omega
    have offset : (pathAddress+i.val)%BackingStore.pageSize = 0x105+i.val := by change (0x407105+i.val)%4096 = _; omega
    rw [p,cell] at entry
    cases Option.some.inj entry
    rwa [offset] at value

/-- The exact three conclusions of the consumer's ExecPathStable, once the
saved register and the old image bytes have been established at the issue. -/
theorem stable_of_pending {s : KernelState} {tid : Tid} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid)
    (address : (Engine.syscallArguments call.entry.context).arg1.toNat = pathAddress)
    (bytes : Extra.taskBytes s tid pathAddress (pathBytes ++ [0])) :
    ∃ S : KernelData → Prop, S s.external ∧
    (∀ {c : Context} {id start count rem stack}, S c.kernel →
      (Execve.execute (Engine.syscallArguments call.entry.context)).run c =
        .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind)) ∧
    ∀ k, S k → ∀ space allocation path, k.currentSpace? = some space →
      Files.copyPath space k.backing (Engine.syscallArguments call.entry.context).arg1.toNat allocation =
        .copied path → path = pathBytes := by
  refine ⟨fun k => k.currentTask? = some call.task ∧ PathPage k call.task.space,⟨?_,page_of_bytes mi other call bytes⟩,?_,?_⟩
  · simp only [KernelData.currentTask?,call.selected,Option.bind_some,TaskAt.lookup call.toTaskAt] <;> rfl
  · intro c id start count rem stack held _ boundary
    have grow := (KernelFrame.Grows.refl (k := c.kernel)).grow ⟨id⟩ start count stack boundary
    have q := grow.quiet
    have tasks : (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind).task? = c.kernel.task? := by
      funext t; simp only [KernelData.task?,q.tasks]
    exact ⟨by simpa only [KernelData.currentTask?,tasks,q.current] using held.1,held.2.grow _ _ _ _ _⟩
  · intro k held sp allocation path space copied
    rw [address] at copied
    exact held.2.copied (by simpa only [KernelData.currentSpace?,held.1,Option.bind_some] using space) allocation copied

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
