import ProvableZdr.Gate.Contracts.Wire.NoPacketEffect
import ProvableZdr.Gate.Contracts.Wire.Completion
import ProvableZdr.Gate.Contracts.Wire.ReturningPacketMonitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A returning short count or errno without a packet preserves the wire
prefix. The REP observer closes the attempt even if no ciphertext was sent. -/
theorem frame_error_effect {h e c w pre issued old ch f next b i value}
    (inv : Invariant installed h e.before w)
    (p : PendingSend installed h e c w pre issued old ch f next b i)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (call : e.call = some c) (pid : c.tid = pid1) (write : c.nr = 1)
    (cut : ReturningCut e.after 0x400170 value) (short : value.toInt < Int.ofNat f.encode.size)
    (empty : e.events = []) (kernel : PacketKernelUpdate e.before e.after)
    (machine : Control.MachineControl (h ++ [e]) e.after) :
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  have frame := packet_kernel_facts inv.endpoint kernel
  have ns := nsm_silent (e := e) frame.nsm
  obtain ⟨actor,result⟩ := packet_call_result call pid cut
  obtain ⟨good,windows⟩ := returning_empty_monitor p call pid write result short empty ns
  have attempts := write_attempts_of_windows inv.endpoint.refined.attempts frame call pid write actor (.inl empty) windows
  have sess := (observed_short_write p call pid write result short empty frame.nsm []).1
  have post : monAt installed (h ++ [e]) = {observe installed (monAt installed h) e with pos := (monAt installed h).pos+1} := by
    simp only [monAt,monitor,List.foldl_append,List.foldl_cons,List.foldl_nil]
  have trunc := (short_write _ p.phase).1
  have phase : (monAt installed (h ++ [e])).session.phase = .truncating := by rw [post]; exact (congrArg Session.phase sess).trans trunc
  have limit : SendPendingCut installed (h ++ [e]) := by
    intro _
    rw [post]
    change (observe installed (monAt installed h) e).session.pending.size < 8
    rw [sess,(short_write _ p.phase).2.2]; decide
  have att : ∀ key, siteAt (h ++ [e]) e.after ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt installed (h ++ [e])).session.phase = .load key ∨
        ∃ g, (monAt installed (h ++ [e])).session.phase = .sending g (.load key)) →
        AttestedKey installed (h ++ [e]) e.after key := by
    intro key _ alternatives
    rw [phase] at alternatives
    rcases alternatives with bad | ⟨g,bad⟩ <;> contradiction
  have wire : WireRefinement installed (h ++ [e]) e.after w := by
    cases cut with
    | parked away found ph _ _ => exact wire_at_parked_return away found ph att
    | live sel pc ax =>
      have atPC : e.after.RIP.toNat = ReleasePC.writeRet := congrArg BitVec.toNat pc
      apply wire_at_write_return (e := e) (ret := value.toInt) (f := f) (next := next) sel atPC _ att
      refine ⟨⟨h,pre,issued,[],old,w,ch,b,i,c,rfl,send_return_origin p entry,call,pid,write,result,p,
        fun eq => (Int.ne_of_lt short eq).elim⟩,fun _ => congrArg BitVec.toInt ax,?_,?_,?_⟩
      · intro doc; exact ((by decide : ReleasePC.writeRet ≠ ReleasePC.documentCmp) (atPC.symm.trans doc)).elim
      · intro jump; rw [atPC] at jump
        exact ((by decide : ReleasePC.writeRet ∉ ReleasePC.writeJumps) jump).elim
      · intro rep; rw [atPC] at rep
        exact absurd rep (by decide)
  have low a lo hi := (frame.gateByte a).trans (inv.endpoint.memory.lowPagesClear a lo hi)
  have cuts := wrapper_return_machine_cuts (w := w) cut (.inr rfl) limit low
  obtain ⟨kill,life⟩ := wrapper_return_process_cuts inv.endpoint.refined.lifetime cut (.inr rfl) call pid
    (.inl write) frame.taskKeys frame.groupKeys
  exact no_packet_attempt_effect inv p call pid write actor empty kernel good attempts cuts wire machine kill life (.of_short call result short)

end ProvableZdr.Gate.Contracts.Wire
