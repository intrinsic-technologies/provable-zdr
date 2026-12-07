import ProvableZdr.Gate.Contracts.Wire.PacketKernel
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.Network

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserPrelude

private theorem file_shape {h s w} (inv : Invariant installed h s w) (nonempty : h ≠ []) :
    ModelFileShape s.external.fileSystem := by
  cases inv.reached with
  | boot => contradiction
  | @snoc h before d _ es _ _ => exact shape_after (inv.edges ⟨before,d,s,es⟩ (by simp)).files

private theorem write_no_exec {e : Edge} {c} (call : e.call = some c) (write : c.nr = 1)
    (t : Tid) : executed e t = false := by
  cases d : e.decision <;> simp [executed,d]
  cases cur : e.before.external.current with
  | none => simp [cur]
  | some tid =>
    by_cases eq : tid = t
    · subst t
      cases pending : e.before.external.pendingSyscall? tid with
      | none => simp [Edge.call,d,cur,pending] at call
      | some p =>
        have found : e.before.external.task? tid = some p.task := Option.get_mem p.present
        have ph := p.pending
        have off : p.task.phase ≠ .exec := by
          intro ex
          change p.task.phase.syscallEntry?.isSome = true at ph
          simp [ex,Task.Phase.syscallEntry?] at ph
        simp [Edge.call,d,cur,pending] at call
        subst c
        have nr : Engine.syscallNumber p.entry.context ≠ 59 := by
          intro isExec
          change (Engine.syscallNumber p.entry.context).toNat = 1 at write
          rw [isExec] at write
          contradiction
        simp [cur,found,off,pending]
        split
        · rename_i isExec; exact (nr isExec).elim
        · rfl
    · simp [cur,eq]

/-- A socket write can neither change a file nor append to a tty, and it
cannot be an exec transition. Its retained socket satisfies the write policy. -/
theorem first_packet_edge_facts {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w) (send : PendingSend installed h e c w pre issued old ch f next b j)
    (kernel : PacketKernelUpdate e.before e.after) (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1) :
    EdgeFacts installed e := by
  have frame := packet_kernel_facts inv.endpoint kernel
  obtain ⟨⟨task,phase,current,sockets,found,alive,update⟩⟩ := kernel
  have shape := file_shape inv (by obtain ⟨rest,hist,_⟩ := send.origin; rw [hist]; simp)
  refine ⟨onlyModelFile_of_frame shape ?_,inv.endpoint.sockets,frame.sockets,?_,?_,?_⟩
  · exact ⟨by rw [update]; rfl,fun _ _ _ _ => by rw [update]; rfl⟩
  · intro tty
    have same : e.after.external.tty? tty = e.before.external.tty? tty := by rw [update]; rfl
    unfold ttyWritten
    rw [same]
    cases e.before.external.tty? tty <;> simp
  · intro other obs
    obtain rfl := Option.some.inj (call.symm.trans obs)
    exact write_permitted send pid write
  · intro t executedHere
    rw [write_no_exec call write] at executedHere
    contradiction

/-- A live pending send excludes every earlier deadline-overflow edge. -/
theorem first_packet_overflow {h e c w pre issued old ch f next b j}
    (inv : Invariant installed h e.before w) (send : PendingSend installed h e c w pre issued old ch f next b j) :
    OverflowSeen h → AfterOverflow installed e := by
  intro prior
  have paused := (inv.endpoint.overflow prior).1
  rw [send.phase] at paused
  contradiction

end ProvableZdr.Gate.Contracts.Wire
