import ProvableZdr.Llama2c.RunState.Machine.WriterFileTable
import ProvableZdr.Llama2c.Main.Exit.Status

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Musl.Stdio Llama2c.Calls Mallocng Llama2c.Main.Exit

/-- At the physical status-1 call, the completed pipe callback supplies all the
    FILE and shutdown words even when timers expired after the caller's push. -/
theorem messageStatusAtPush {l s J c m v args above} {x : LinuxUserProofs.VM.State image} {u frames}
    (input : MessageInput l s J c) (frame : MessageStore c m)
    (window : Window m (word v 4) 2216 above) (floor : 0x419000≤(word v 4).toNat-2216)
    (sp : word args 4=word v 4-8) (fs : word args 53=0x418078) (status : word args 7=1)
    (history : TimersExpired (Diagnostic.pushed v m 0x4017b9) x.machine.external)
    (entered : Thread.enterFn image "exit" args x.machine.external frames=some u)
    (timers : ReachableTimersQuiet x.machine l.tid)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (travel : TravelReady l x.machine) :
    ExitPath l x.machine (163+armedCount x.machine.external) := by
  let caller : Call := ⟨args,x.machine.external⟩
  have push := window.writeAt (k:=8) (n:=8) (by decide) (by decide)
  have height : (word v 4-8).toNat=(word v 4).toNat-8 := window.at_ (k:=8) (by decide)
  have address : 0x419000≤(word v 4-8).toNat := by
    rw [height]; exact Nat.le_trans floor (Nat.sub_le_sub_left (by decide) _)
  have kept := frame.afterLink _ (0x4017b9 : BitVec 64) address push window.injective
  have physical := kept.afterTimers history
  have words := physical.shutdown input
  have edit := KeptBytes.store m (word v 4-8) (0x4017b9 : BitVec 64)
  have space := (congrArg (·.getD {}) history.memory.1).trans edit.space
  have room : Window caller.mem caller.rsp 2208 (above+8) := by
    change Window x.machine.external (word args 4) _ _
    rw [sp]; exact (window.lower (d:=8) (by decide)).of_space space
  have bottom : 0x419000≤caller.rsp.toNat-2208 := by
    change 0x419000≤(word args 4).toNat-2208
    rw [sp,height,Nat.sub_sub]; exact floor
  exact statusFromCall (l:=l) (caller:=caller) (files:=[]) 1 entered status (.inr rfl)
    (physical.exitFiles input) room bottom fs words.1 (by simp) words.2.1 words.2.2
    physical.selected timers ag run travel

end ProvableZdr.Llama2c.RunState.Machine
