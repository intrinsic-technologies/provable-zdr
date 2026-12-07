import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Block
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.ScannerImage
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.WritesChat
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.WritesVf
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.WritesInt
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.WritesLib

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.Main.BuildTokenizerSampler Parts.Chat Img
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

structure ScanSymbol (f : Sym) : Prop where
  member : Certificates.ChatCode.RegisteredExt.chatAllocMember f
  inner : f ≠ "main"
  nonCore : f ≠ "printf_core"
  writes : ∀ {F}, Img.image.func f = some F → ∀ {b body}, F.blocks b = some body → BodyKeeps body
  pc : ∀ {e}, Img.image.entry f = some e → ∀ i, MallocReach.ordinaryPC (e.place.pc e.fn.code i) = true

private theorem certify {f e} (hit : Img.image.entry f = some e)
    (mem : Certificates.ChatCode.RegisteredExt.chatAllocMember f) (inner : f ≠ "main") (nonCore : f ≠ "printf_core")
    (writes : ∀ b body, e.func.blocks b = some body → BodyKeeps body)
    (pcs : (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
      (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k)) = true) : ScanSymbol f := by
  refine ⟨mem,inner,nonCore,?_,?_⟩
  · intro F found b body block
    cases Option.some.inj ((Image.func_of_entry hit).symm.trans found)
    exact writes b body block
  · intro e' found i
    cases Option.some.inj (hit.symm.trans found)
    exact List.all_eq_true.mp pcs _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

local macro "scan_symbol " id:ident lit:str writes:ident : command => do
  let fn := Lean.mkIdent (`ProvableZdr.Llama2c.Img.Fn ++ id.getId ++ `fn)
  let place := Lean.mkIdent (`ProvableZdr.Llama2c.Img ++ Lean.Name.mkSimple ("place_" ++ id.getId.toString))
  `(private def $id : { f : Sym // ScanSymbol f } :=
    ⟨$lit, certify (show Img.image.entry $lit = some ⟨$fn,$place⟩ from rfl)
      (.inl (by decide)) (by decide) (by decide) $writes (by decide +kernel)⟩)

namespace ScanSymbols
scan_symbol chat "chat" writes_chat
scan_symbol vfscanf "vfscanf" writes_vfscanf
scan_symbol __intscan "__intscan" writes___intscan
scan_symbol sscanf "sscanf" writes_sscanf
scan_symbol vsscanf "vsscanf" writes_vsscanf
scan_symbol __shgetc "__shgetc" writes___shgetc
scan_symbol __shlim "__shlim" writes___shlim
scan_symbol __toread "__toread" Llama2c.ReadCheckpoint.CheckpointNoHeapWrites.wtoread
scan_symbol __uflow "__uflow" writes___uflow
scan_symbol memchr "memchr" Llama2c.ReadCheckpoint.CheckpointNoHeapWrites.wmemchr
scan_symbol memcpy "memcpy" Llama2c.ReadCheckpoint.CheckpointNoHeapWrites.wmemcpy
scan_symbol string_read "string_read" Llama2c.ReadCheckpoint.CheckpointNoHeapWrites.wstring_read

private def catalog : List { f : Sym // ScanSymbol f } := [chat, vfscanf, __intscan, sscanf, vsscanf, __shgetc, __shlim, __toread, __uflow, memchr, memcpy, string_read]

theorem get {f} (h : f ∈ scanNames) : ScanSymbol f := by
  have all_ : scanNames.all (fun g => decide (g ∈ catalog.map Subtype.val)) = true := by decide +kernel
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp all_ _ h))
  exact a.property
end ScanSymbols

theorem ScanSymbol.reach {f} (h : ScanSymbol f) (b) : Certificates.ChatCode.ReachExt.chatReach f b := by
  rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore h.nonCore]
  trivial

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
