import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Contracts.Attempt.Wait

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The two attestation call numbers each have one SYSCALL row in the measured image. -/
theorem attest_return_pc {entry : SyscallEntry} {nr : Nat}
    (measured : Coverage.MeasuredEntry entry)
    (number : (Engine.syscallNumber entry.context).toNat = nr) (which : nr = 16 ∨ nr = 318) :
    entry.returnPoint.rip = (if nr = 16 then 0x4000f8 else 0x400157) := by
  obtain ⟨pc,ret,registers,_⟩ := measured
  have row := registers.row
  rw [number] at row
  rcases which with rfl | rfl
  · have ip : pc.toNat = 0x4000f6 := by simpa [Coverage.syscallRows] using row
    have actual : pc = 0x4000f6 := BitVec.toNat_inj.mp ip
    rw [ret,actual]
    rfl
  · have ip : pc.toNat = 0x400155 := by simpa [Coverage.syscallRows] using row
    have actual : pc = 0x400155 := BitVec.toNat_inj.mp ip
    rw [ret,actual]
    rfl

/-- At a reply resuming PID 1 in user mode, its new RIP is the continuation of
the saved entry. The incoming syscall task excludes both other context sources. -/
private theorem live_pc_of_pending {s u : KernelState} {entry : SyscallEntry} {task : Task}
    (frame : Coverage.CtxFrame s u) (found : s.external.task? pid1 = some task)
    (pending : task.phase = .syscall entry) (active : Control.selected u) :
    u.RIP = entry.returnPoint.rip := by
  obtain ⟨ctx,held,pc,_⟩ := frame.live active
  rcases held with ⟨selected,_⟩ | ⟨old,lookup,parked⟩ | ⟨old,saved,v,lookup,held,rfl⟩
  · have user := selected.2
    simp [found,pending,Task.Phase.isUser] at user
  · cases Option.some.inj (found.symm.trans lookup)
    rw [pending] at parked
    contradiction
  · cases Option.some.inj (found.symm.trans lookup)
    rcases held with same | ⟨w,blocked⟩ | ⟨code,interrupted⟩
    · cases Task.Phase.syscall.inj (pending.symm.trans same)
      exact pc
    · rw [pending] at blocked
      contradiction
    · rw [pending] at interrupted
      contradiction

/-- A live return from either attestation wrapper lands at its measured continuation,
including replies that return an errno. -/
theorem attest_reply_return_pc {s answers u es c} (mi : MachineInv s)
    (frame : Coverage.CtxFrame s u)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 16 ∨ c.nr = 318) (active : Control.selected u) :
    u.RIP = (if c.nr = 16 then 0x4000f8 else 0x400157) := by
  obtain ⟨ref,_,num,_,_⟩ := Contracts.Attempt.call_reply rfl call
  obtain ⟨lookup,phase,_⟩ := Contracts.Attempt.ref_task ref
  have found : s.external.task? pid1 = some ref.task := parent ▸ lookup
  have measured : Coverage.MeasuredEntry ref.entry := by
    first | exact mi.pid1Ctx.pending found phase | simpa only [phase] using mi.pid1Ctx ref.task found
  exact (live_pc_of_pending frame found phase active).trans (attest_return_pc measured num.symm number)

end ProvableZdr.Gate.Contracts.Wire
