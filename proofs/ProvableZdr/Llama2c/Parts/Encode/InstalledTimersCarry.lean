import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode

open Musl.Stdio Llama2c.BuildTokenizer.Encode

namespace InstalledTimersCarry

/-- Timer expiry updates an open file description. All the caller's saved
    stack slots and strings are read from the same memory. -/
private theorem savedAfterExpiry {entry outer tokens bytes user m}
    (saved : EncodeFrameSaved entry outer tokens bytes user m) (file st dl tm) :
    EncodeFrameSaved entry outer tokens bytes user (expiredKernel m file st dl tm) where
  eos := saved.eos
  ret := saved.ret
  bx := saved.bx
  bp := saved.bp
  r12 := saved.r12
  r13 := saved.r13
  r14 := saved.r14
  r15 := saved.r15
  steps := saved.steps
  saves := ⟨saved.saves.bank, saved.saves.ret⟩
  arr := saved.arr
  prevUser := saved.prevUser
  tr := saved.tr
  tok := saved.tok
  renderedPtr := saved.renderedPtr
  formatPtr := saved.formatPtr
  userText := saved.userText
  rendered := saved.rendered

/-- Reuse the selected heap and the same permutation witness for each
    vocabulary table. The singleton expiry preserves their backing bytes. -/
private theorem extrasAfterExpiry {l entry m J need file st dl tm}
    (p : ChatPersistent l entry m)
    (ex : ChatEncodeExtras l entry m J need)
    (after : ChatPersistent l entry (expiredKernel m file st dl tm)) :
    ChatEncodeExtras l entry (expiredKernel m file st dl tm) J need := by
  refine ⟨mainHeapState_of_local (W := []) ex.mainHeap p.window p.layout
    rfl rfl (by simp) (fun _ _ _ => rfl), ex.maxTokenLen, ?_,
    after.zero, after.low, after.process, ex.dataRoom⟩
  intro t ptr vocab stored nz
  obtain ⟨src, sorted, keys⟩ := ex.sortedValid t ptr vocab stored nz
  refine ⟨src, ?_, keys⟩
  exact ⟨sorted.read, fun i hi => ⟨(sorted.entry i hi).ptr, (sorted.entry i hi).str⟩,
    sorted.id, sorted.inside, sorted.covers, sorted.order⟩

end InstalledTimersCarry

/-- Carry the selected post-sort frame, heap extras and registers across timer expiries. -/
theorem installedTimers : InstalledTimers := by
  intro ec entry user phase J w m k installed times
  induction times with
  | refl => exact installed
  | @expire m _ file desc st dl tm found target armed _ ih =>
    apply ih
    have one := TimersExpired.expire tm found target armed (.refl _)
    have persistent := installed.persistent.afterTimers one
    have spent :
        Loop.pipeSpent ec.launch (expiredKernel m file st dl tm) ≤
          Loop.pipeSpent ec.launch ec.outer.mem := by
      rw [Guide.spentAfterTimers ec.launch one]
      exact installed.spent
    exact {
      sp := installed.sp
      text := installed.text
      array := installed.array
      obj := installed.obj
      count := installed.count
      bos := installed.bos
      controls := installed.controls
      df := installed.df
      sorted := installed.sorted
      persistent := persistent
      extras := InstalledTimersCarry.extrasAfterExpiry installed.persistent installed.extras persistent
      stdio := Loop.stdioAfterTimers installed.stdio one
      input := Guide.windowAfterTimers one installed.input
      task := installed.task.of_tasks rfl rfl
      spent := spent
      saved := InstalledTimersCarry.savedAfterExpiry installed.saved file st dl tm
    }

end ProvableZdr.Llama2c.Parts.Encode
