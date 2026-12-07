import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Memory

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
open Musl.Stdio Llama2c.Calls Llama2c.ChatLoop.Output

theorem lineSetup {l ds H tokens m J phase epoch user pos s w c}
    (pM : ChatPersistent l (atPrefix l ds) m)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens) m J phase epoch user pos)
    (hW4 : word w 4 = Alloc.sp (chatCaller (atPrefix l ds)))
    (hWFs : word w 53 = 0x418078) (dir : w[22].get 1 = 0)
    (hCap : Loop.pipeSpent l m + 1 ≤ Spec.Llama2c.outMax)
    (args : Newline.Args (.eos s) w m c) :
    FileEntry .newline l (atPrefix l ds) J c phase ∧
    (∃ ep, Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop tokens)
      c.mem J phase ep user pos) ∧
    memLoad c.mem (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 =
      memLoad m (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 ∧
    memLoad c.mem (mainBase (atPrefix l ds) + 384) 64 = memLoad m (mainBase (atPrefix l ds) + 384) 64 ∧
    Loop.pipeSpent l c.mem = Loop.pipeSpent l m := by
  let entry := atPrefix l ds
  have hFiles : ((chatActivationAt l ds H).loop tokens).files = [] := rfl
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  change 32712 ≤ (mainBase entry + 968).toNat at hLow
  change (mainBase entry + 968).toNat + 56 ≤ Memory.userLimit at hHi
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hPRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [args.rsp, hW4, hSpEq]; bv_omega
  have hPRspNat : c.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact pM.window.at_ (by decide : 3360 ≤ 32712)
  have hW4Sub8 : word w 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [← args.rsp]; exact hPRsp
  have hPushFr : KeptBytes m c.mem [(word w 4 - 8, 8)] := args.mem ▸ KeptBytes.store m (word w 4 - 8) (Newline.pc (.eos s))
  have hPushF := pM.belowChatSp_facts (w := (word w 4 - 8, 8)) (k := 3360)
    (by decide) (by decide) (by dsimp only; decide) hW4Sub8
  have pP := pM.afterLocalWrites hPushFr (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.1)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.1)
    (fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.2.1)
  have hPushHigh : ∀ r ∈ ([(word w 4 - 8, 8)] : List Range), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => by obtain rfl := List.mem_singleton.mp hr; exact hPushF.2.2.2
  have hKsP : { ({ l.initial with external := m }) with external := c.mem } = { l.initial with external := c.mem } := rfl
  have stdioP : PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := c.mem } :=
    hKsP ▸ Prompt.stackWindow (s := { l.initial with external := m }) (hFiles ▸ mem.stdio) hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hPushHigh r hr))
  have inputP : ChatInputAt l { l.initial with external := c.mem } phase :=
    hKsP ▸ Prompt.inputAfterStack (s := { l.initial with external := m }) mem.input (hFiles ▸ mem.stdio).staticIn hPushFr
      (pM.stackApart hPushHigh)
      (fun i hi r hr => pM.apartFromStatic (ChatPersistent.stdinLiveByteBound (hFiles ▸ mem.stdio).staticIn hi) (hPushHigh r hr))
  have taskP : CallsTaskEntry c.mem l.tid := by
    obtain ⟨_,eq⟩ := hPushFr.eq
    exact mem.task.of_tasks (by rw [eq]) (by rw [eq])
  have hTimP : VisitTimers epoch c.mem := mem.quiet.afterWrites hPushFr
  have hSpentP : Loop.pipeSpent l c.mem = Loop.pipeSpent l m := spentHigh pM.window.injective hPushFr hPushHigh
  have hSbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m c.mem :=
    StdoutBytesKept.of_bytes pM hPushFr.bytes (fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      have hW1 : (word w 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by rw [← args.rsp]; exact hPRspNat
      exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
  have hSpPush : c.mem.currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]; rfl
  have hFsPush : c.mem.fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := hPushFr.eq; rw [eq]
  have hProcPush : c.mem.currentProcess? = m.currentProcess? := currentProcess_of_kept_pw hPushFr
  have hPFs : word c.args 53 = 0x418078 := (congrArg Prod.fst args.controls).trans hWFs
  have hCapP : Loop.pipeSpent l c.mem + 1 ≤ Spec.Llama2c.outMax := by rw [hSpentP]; exact hCap

  obtain ⟨held,count,slot,_⟩ := afterOutput pM pP mem stdioP inputP taskP hSpPush hFsPush hSbkPush
  exact ⟨⟨args.byte,args.canReturn,hPRsp,hPFs,args.df ▸ dir,pP,stdioP,inputP,taskP,hCapP⟩,held,count,slot,hSpentP⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
