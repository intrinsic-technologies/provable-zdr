import ProvableZdr.Llama2c.Parts.Chat.EncodeSlice.Walk

namespace ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Llama2c.Main.BuildTokenizerSampler Llama2c.BuildTokenizer.Encode Img.Fn.encode

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

private theorem writes0 : BodyKeeps (b0 Img.place_encode) := by check_file_body b0
private theorem writes1 : BodyKeeps (b1 Img.place_encode) := by check_file_body b1

theorem selectedPath {ec : ChatCall} (ready : Ready ec)
    (apart : Basic.Space.FilesApart ec.outer.mem) (stack : List (Frame KernelData)) (hs : ChatStack stack) :
    ∃ u w kind, u[4] = ⟨64,ec.outer.rsp - 88⟩ ∧ RegistersKeptBut [4,19] ec.outer.args u ∧
      Inputs u w ∧ (memLoad (setupMem ec.outer) (word u 7 + 16) 64 = 0 ↔ kind = Allocation.index) ∧
      Walk (block 0 b0 ec.outer.args ec.outer.mem stack)
        (block kind.label kind.body w (setupMem ec.outer) stack) := by
  obtain ⟨u,g0,sp,kept⟩ := prologue ec.outer stack ready.stack ready.eos ready.text
  obtain ⟨rd,_⟩ := ready.select u sp kept
  obtain ⟨w,g1,inputs⟩ := selectIndex u (setupMem ec.outer) stack rd
  have p0 := withinBlock (StepsN.of_blockStep (F := ir Img.place_encode) encodeFn g0) rfl hs
    (by decide : 0 + max 1 ((counts 0).length - 0) ≤ (counts 0).length)
    (by decide +kernel : code.firsts.get 0 + (counts 0).length ≤ 17)
    writes0 (Certificates.ChatCode.Locality.Encode.blocks 0 _ rfl) apart
  have apart' : Basic.Space.FilesApart (setupMem ec.outer) := by
    obtain ⟨_,m⟩ := (setupFrame ec.outer).eq
    unfold Basic.Space.FilesApart
    rw [(setupFrame ec.outer).space,m]
    exact apart
  have path {t} (go : (block 1 b1 u (setupMem ec.outer) stack).blockStep Img.image = .next t) :=
    withinBlock (StepsN.of_blockStep (F := ir Img.place_encode) encodeFn go) rfl hs
      (by decide : 0 + max 1 ((counts 1).length - 0) ≤ (counts 1).length)
      (by decide +kernel : code.firsts.get 1 + (counts 1).length ≤ 17)
      writes1 (Certificates.ChatCode.Locality.Encode.blocks 1 _ rfl) apart'
  split at g1
  · rename_i z
    exact ⟨u,w,.index,sp,kept,inputs,⟨fun _ => rfl, fun _ => z⟩,p0.trans (path g1)⟩
  · rename_i nz
    exact ⟨u,w,.scratch,sp,kept,inputs,⟨fun h => (nz h).elim, fun h => nomatch h⟩,p0.trans (path g1)⟩

end ProvableZdr.Llama2c.Parts.Chat.EncodeSlice
