import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

/-- Rebase the reader at its entry before replaying the spills. This makes the
    untimed scalar contract applicable to a timed instruction prefix. -/
structure Rebased (l : Launch) (c d : Call) (k : KernelData) : Prop where
  args : d.args = c.args
  prepared : ReadRequest.prepared d 0x4177e8 = k
  env : Prompt.ScalarReadEnv l d
  input : ReadRequest.Input d 0x4177e8 0
  post : ∀ {before answers w t e r pipe copied value}, Prompt.ScalarReadOutcome l d before answers w t e r pipe copied value →
    Prompt.ScalarReadOutcome l c before answers w t e r pipe copied value

theorem Rebased.request {l c d k regs} (h : Rebased l c d k)
    (req : ReadRequest.Request c 0x4177e8 0 True regs) : ReadRequest.Request d 0x4177e8 0 True regs := by
  cases c; cases d; obtain rfl := h.args
  exact {req with}

theorem rebase {l c k} (env : Prompt.ScalarReadEnv l c) (input : ReadRequest.Input c 0x4177e8 0)
    (tm : TimersExpired (ReadRequest.prepared c 0x4177e8) k) : ∃ d, Rebased l c d k := by
  generalize eq : ReadRequest.prepared c 0x4177e8 = initial at tm
  induction tm generalizing c with
  | refl => exact ⟨c,rfl,eq,env,input,id⟩
  | @expire m k file opened st dl time found target armed rest ih =>
    let d : Call := {c with mem := expiredKernel c.mem file st dl time}
    obtain ⟨_,fr⟩ := (ReadRequest.frame c 0x4177e8).eq
    have lookup : c.mem.openFiles.openFiles.get? file = some opened := by simpa only [←eq,fr] using found
    have tick := (TimersExpired.refl c.mem).appendExpiry time lookup target armed
    have prep : ReadRequest.prepared d 0x4177e8 = expiredKernel m file st dl time := by
      rw [←eq]; simp only [ReadRequest.prepared, ReadRequest.spills,StackWords.save,d,StackWords.slot,Call.rsp,
        memStore_expiredKernel]
    have ready : Prompt.ScalarReadEnv l d := { env with
      pipes := Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl time env.pipes lookup target
      file := env.file.ofFields rfl (fun _ _ _ => rfl)
      quiet := currentQuiet_expiredKernel env.quiet file st dl time
      plain := noKvm_expiredKernel env.plain file st dl time
      handler := fun h => env.handler ((handlerAt_expiredKernel file st dl time).mp h) }
    have pre : ReadRequest.Input d 0x4177e8 0 := { input with
      room := ⟨input.room.read,input.room.write,input.room.apart⟩
      file := ⟨input.file.read,input.file.write,input.file.injective⟩ }
    obtain ⟨reader,more⟩ := ih ready pre prep
    refine ⟨reader,more.args,more.prepared,more.env,more.input,?_⟩
    intro before answers w out e r pipe n val h
    have actual := more.post h
    obtain ⟨prior,history,parked⟩ := actual.entered
    rw [prep] at history
    have earlier : TimersExpired (ReadRequest.prepared c 0x4177e8) prior := by
      rw [eq]; exact .expire time found target armed history
    refine {actual with
      entered := ⟨prior, earlier, parked⟩
      saved := {actual.saved with}
      afterStaticFile := fun id f hf kind => actual.afterStaticFile id f (timers_static_lookup tick hf kind) kind
      afterTableQuiet := fun quiet => actual.afterTableQuiet ((⟨.refl _,quiet⟩ : Output.VisitTimers c.mem c.mem).afterExpiry tick).quiet
      afterFaultProcess := fun h => actual.afterFaultProcess (h.ofTables rfl rfl rfl rfl) }

end ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
