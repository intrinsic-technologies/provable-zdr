import ProvableZdr.Llama2c.Launch.Safety
import ProvableZdr.Llama2c.Musl.Stdio.Heap
import ProvableZdr.Llama2c.Musl.Stdio.LaunchInv

namespace ProvableZdr.Llama2c
open LinuxUser LinuxUserProofs X86Proofs.VM
open Spec.Llama2c

/-- A completed library operation shares one heap ghost state between the allocator
and the owned open FILEs. The stable FILE representation is indexed by the original
session, the open-file list and the current input phase. -/
abbrev LibraryBoundary (img : Image KernelData) (foreign : List Range) (H : Mallocng.HeapState)
    (session : Musl.Stdio.Session) (files : List Musl.Stdio.OpenFileSlot) (phase : Musl.Stdio.InputPhase)
    (current : KernelState) (tid : Tid) : Prop :=
  L2Inv (fun k => Mallocng.HeapInv ⟨img.code,foreign⟩ k H)
    (Musl.Stdio.StdioInv session (Musl.Stdio.FileHeap.owns H) files phase)
    session.initial current tid session.pty session.ckpt session.tok

/--  supplies the empty mallocng state for the frozen loader image. -/
def HeapAtLaunch (img : Image KernelData) : Prop :=
  ∀ {initial tid launch input body sys user tty ckpt tok},
    L2LaunchFor elfBytes initial tid launch input body sys user tty ckpt tok →
    ∃ H : Mallocng.HeapState, H.ctx.initDone = 0 ∧ H.regions = [] ∧ Mallocng.HeapInv ⟨img.code,[]⟩ initial.external H

/-- A launch fixes one heap and one input tail. While there are no heap
regions any choice of protected caller ranges mapped at launch (the ELF segments, the
launch-mapped stack window, the TLS block) is compatible with that heap. -/
structure InitialBoundary (img : Image KernelData) (initial : KernelState) (tid : Tid)
    (sys user : List UInt8) (tty : TtyId) (ckpt tok : FileId) : Prop where
  established : ∃ H : Mallocng.HeapState, ∃ tail : List Tty.Input,
    H.ctx.initDone = 0 ∧ H.regions = [] ∧ H.allocs = [] ∧ ∀ foreign,
      Mallocng.RangesMapped initial.external foreign →
      LibraryBoundary img foreign H ⟨initial,tty,ckpt,tok,sys,user,tail⟩ [] (.system 0) initial tid

theorem initialBoundary {img : Image KernelData} (heap : HeapAtLaunch img)
    {initial tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor elfBytes initial tid launch input body sys user tty ckpt tok) :
    InitialBoundary img initial tid sys user tty ckpt tok := by
  obtain ⟨H,zero,regions,wf,mem,data⟩ := heap h
  obtain ⟨tail,stdio⟩ := Musl.Stdio.atLaunch h (Musl.Stdio.FileHeap.owns H)
  have allocs : H.allocs = [] := by
    simp [Mallocng.HeapState.allocs,(wf.empty zero).2.2.2.1]
  obtain ⟨mxcsr,fcw,df⟩ := Launch.Safety.controls h.startup
  refine ⟨H,tail,zero,regions,allocs,fun foreign mapped => ⟨⟨?_,?_,
    ⟨data.budget,data.noFile,data.regionsAnon,mapped,data.brk⟩⟩,stdio,
    Launch.Safety.initialSafe h,Launch.Safety.filesApart h.startup,mxcsr,fcw,df⟩⟩
  · exact { wf with regionsForeign := by simp [regions] }
  · exact ⟨mem.fields,mem.rw,mem.ctxRW⟩

end ProvableZdr.Llama2c
