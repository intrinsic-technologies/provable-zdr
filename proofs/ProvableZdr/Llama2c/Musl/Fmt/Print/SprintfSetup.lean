import ProvableZdr.Llama2c.Musl.Stdio.VfprintfEntry
import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfSetupMemory
import ProvableZdr.Llama2c.Musl.Fmt.Print.VsnprintfFields

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

open Stdio
noncomputable abbrev vfEntry (c : Call) (s : List (Frame KernelData)) : Thread KernelData :=
  Vfprintf.block 0 Fn.vfprintf.b0 c.args c.mem s

/-- Exact vfprintf activation after sprintf's GP register saves, vsprintf's
tail jump, and the initialization of the string FILE and its cookie. -/
theorem sprintfToVfprintf {c : PrintCall} (h : SprintfEntry c) (s : List (Frame KernelData)) :
    ∃ d inner, SprintfChild c.toCall (stringBase c) d ∧
      SnFileChild d (stringBase c) (stringFileZero (stringStartMem d) (stringFile (stringBase c)) 29) inner ∧
      StringFileReady inner.mem (stringBase c) (word c.args 7) ∧
      KeptBytes c.mem inner.mem [output c,scratch c] ∧
      StepsLe image 120 (sprintfAt 0 Fn.sprintf.b0 c.args c.mem s)
        (vfEntry inner (vsnprintfChildFrame::sprintfChildFrame::s)) := by
  let B := stringBase c
  obtain ⟨fr,sp⟩ := h.geometry
  obtain ⟨d,child,start⟩ := sprintfToVsnprintf c.toCall fr sp h.al
  obtain ⟨_,saved⟩ := sprintfSlots child fr sp
  have dst : Writable code d.mem (word d.args 7) 1 := by
    rw [child.dest]
    exact saved.writable (h.dst.wr0L rfl (by change 1≤(payload c).length+1 ∧ 0<1; omega))
  let stack := sprintfChildFrame::s
  obtain ⟨v,orient,initialized⟩ := vsnprintfStart d child.sp child.capacity dst stack
  have init := sprintfInitialized h child
  have fr0 := fr.ofSpace init.space
  have file : Region (stringStartMem d) (stringFile B) 232 := fr0.sub 848 232 (by decide) (by decide)
  have df : d.args[22].get 1=0 := by rw [child.df]; exact h.df
  obtain ⟨w,zero,live⟩ := vsnprintfZero file df stack initialized (by decide : 0<29)
  have z := sprintfZeroFootprint h child
  obtain ⟨inner,fields,call_⟩ := stringFileCall live.toSnInitRegs (fr.ofSpace z.space)
    (sprintfKeptTable z (h.tables lockAndLbf (by simp))) stack
  have enter : Thread.enterFn image "vfprintf" inner.args inner.mem (vsnprintfChildFrame::stack)=
      some (vfEntry inner (vsnprintfChildFrame::stack)) := by
    rw [Thread.enterFn_of_func Vfprintf.lookup]; rfl
  rw [enter] at call_
  have finish := StepsLe.blockAt lookupVsnprintf call_ (by decide : max 1 (Fn.vsnprintf.counts 4).length≤16)
  refine ⟨d,inner,child,fields,?_,?_,(((start s).trans orient).trans zero).trans finish |>.mono (by decide)⟩
  · rw [fields.memory,←child.dest]
    exact stringFileFields fr0 (word d.args 7)
  · rw [fields.memory]; exact sprintfHeaderFootprint h child

end ProvableZdr.Llama2c.Musl.Fmt.Print
