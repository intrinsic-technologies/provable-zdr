import ProvableZdr.Llama2c.RunState.Machine.Retimed
import ProvableZdr.Mallocng.AllocMeta.CallMem

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

private theorem wordsAtExpiry {a b : KernelData} (times : TimersExpired a b) (addr : BitVec 64) :
    memLoad b addr 64=memLoad a addr 64 ∧ memByte b addr=memByte a addr := by
  induction times with
  | refl => exact ⟨rfl,rfl⟩
  | expire _ _ _ _ _ ih => exact ih

/-- A field entry may expire timers during its register setup. The actual
    allocator post still frames the original pushed store of the constructor. -/
theorem heapPostBeforeExpiries {c : HeapCall} {k o J depth request}
    (times : TimersExpired c.call.mem k) (space : ∃ sp,c.call.mem.currentSpace?=some sp)
    (post : HeapPost (atStore c k) o J depth request) : HeapPost c o J depth request := by
  let shifted := CallMem.of_timers times space (fun _ => False) []
  have word_ : (atStore c k).call.ret=c.call.ret := (wordsAtExpiry times c.call.rsp).1
  have out : c.call.Returns o :=
    ⟨post.returns.1.trans (congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) word_),
      post.returns.2⟩
  have frame : HeapFrame c c.call.mem o.store J depth := {
    mappings := fun a off => (post.frame.mappings a off).trans (shifted.maps a (by simp))
    bytes := fun a low off outside => (post.frame.bytes a low off outside).trans (wordsAtExpiry times a).2
    files := ⟨post.frame.files.1.trans shifted.files.1,fun p member off low =>
      (post.frame.files.2 p (shifted.files.1 ▸ member) off low).trans (shifted.files.2 p member off low)⟩
    kernel := shifted.kernel.trans post.frame.kernel }
  exact ⟨out,post.inv,post.inj,post.errno,fun a member i bound =>
    (post.keep a member i bound).trans (wordsAtExpiry times _).2,frame,post.sys,post.dataBase,
    post.keepAfterAtLeastOne,post.df,post.charge,post.cold⟩

theorem bytesBeforeExpiries {a b z : KernelData} {ranges} (times : TimersExpired a b)
    (held : BytesKept b z ranges) : BytesKept a z ranges :=
  fun p member i bound => (held p member i bound).trans (wordsAtExpiry times _).2

end ProvableZdr.Llama2c.RunState.Machine
