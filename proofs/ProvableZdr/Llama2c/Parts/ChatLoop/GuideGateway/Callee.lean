import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Print

namespace ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt

theorem timerStore {m k} (time : TimersExpired m k) :
    (∀ a bits, memLoad k a bits = memLoad m a bits) ∧
    k.currentSpace? = m.currentSpace? ∧ k.fileSystem = m.fileSystem ∧
    ∀ a, memByte k a = memByte m a := by
  induction time with
  | refl => exact ⟨fun _ _ => rfl,rfl,rfl,fun _ => rfl⟩
  | expire _ _ _ _ _ ih => exact ih

theorem printTimers {l entry J c kind phase m k} (time : TimersExpired m k)
    (ready : PrintEntry l entry J ⟨c,m⟩ kind phase) :
    PrintEntry l entry J ⟨c,k⟩ kind phase := by
  induction time with
  | refl => exact ready
  | @expire m _ file opened st dl tm found target armed _ ih =>
    have one := TimersExpired.expire tm found target armed (.refl _)
    let a := ready.abi
    exact ih ⟨⟨⟨a.room.read,a.room.write,a.room.apart⟩,a.integerArgs,a.ret,a.halves⟩,
      ready.format,ready.text,ready.fs,ready.df,ready.rsp,ready.persistent.afterTimers one,
      Loop.stdioAfterTimers ready.stdio one,Guide.windowAfterTimers one ready.input,
      ready.task.of_tasks rfl rfl,(by rw [Guide.spentAfterTimers l one]; exact ready.budget)⟩

theorem mapChunk {mode l ds J visits} {src dest : ChatPred} {p x}
    (h : Chunk mode l ds J visits src p x) (f : ∀ {q y}, src q y → dest q y) :
    Chunk mode l ds J visits dest p x := by
  obtain ⟨live,here,step⟩ := h
  exact ⟨live,here,fun h => ⟨(step h).1,fun stop go effects => ((step h).2 stop go effects).imp_right f⟩⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway
