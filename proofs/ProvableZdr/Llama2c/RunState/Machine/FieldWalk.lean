import ProvableZdr.Llama2c.RunState.Machine.Local
import ProvableZdr.Llama2c.RunState.LastSites
import ProvableZdr.Llama2c.RunState.Frame
import ProvableZdr.Mallocng.Calloc.Contract
import ProvableZdr.Llama2c.CallLegs.LocalExpiry

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng Composition.CallLegs Img.Fn.malloc_run_state

/-- The exact field prologue pushes its real return word and enters public
    calloc with the count and width used by the native admission. -/
theorem fieldWalk (f : Field) (v : Regs) (m : KernelData) (outer : Frames)
    (room : Field.Room v m) (input : f.Input v m) :
    ∃ w n, f.Args v w ∧ n≤10 ∧ LocalExpiry.Walk Img.image n (block f.label f.body v m outer)
      (Calloc.blk 0 Img.Fn.calloc.b0 w (f.pushed v m) (f.frames outer)) := by
  obtain ⟨w,step,args⟩ := f.enter v m outer room input
  rw [Calloc.enter0] at step
  have walk := StepsN.of_blockStep (F:=ir π) lookup step
  have body : (ir π).blocks f.label=some f.body := by cases f <;> rfl
  refine ⟨w,_,args,?_,LocalExpiry.Walk.ofBlock (fn:=ir π) walk lookup ?_ (wrapperLocal Img.image.code π _ _ body)⟩
  · change max 1 (((ir π).counts f.label).length-0) ≤ 10
    cases f <;> decide
  · change 0 + max 1 (((ir π).counts f.label).length-0) ≤ ((ir π).counts f.label).length
    cases f <;> decide

/-- All ten instructions up to the first field call tolerate timer expiry. -/
theorem prologueWalk (c : Call) (outer : Frames) (room : StackWords.Room 6 c)
    (dimension : Field.Has32 (saved c) (word c.args 6) 4096) :
    ∃ w n, Started c w ∧ n≤10 ∧ LocalExpiry.Walk Img.image n (block 0 (b0 π) c.args c.mem outer)
      (block 1 (b1 π) w (saved c) outer) := by
  obtain ⟨w,⟨n,le,steps⟩,started⟩ := prologue c outer room dimension
  refine ⟨w,n,started,le,LocalExpiry.Walk.ofBlock (fn:=ir π) steps lookup ?_
    (wrapperLocal Img.image.code π 0 (b0 π) rfl)⟩
  change 0+n ≤ 10
  simpa using le

end ProvableZdr.Llama2c.RunState.Machine
