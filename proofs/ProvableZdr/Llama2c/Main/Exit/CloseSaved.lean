import ProvableZdr.Llama2c.Main.Exit.WriterCells
import ProvableZdr.Llama2c.Main.Exit.OutputBranch

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls StackWords
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

/-- Exact shallow return words and FILE cells used once stdout's writer returns. -/
structure CloseSaved (c : ExitCall) (parent outer : Call) (m : KernelData) : Prop where
  area : StreamArea c.rsp m
  view : Musl.Stdio.Exit.View parent [] m
  stderr : FileRep m Musl.Stdio.stderr .stderr
  access : FileAccess m (ExitFile.fp outer)
  consumed : ExitFile.consumed m (ExitFile.fp outer)
  footer : ExitFile.Footer outer m
  link : memLoad m (c.rsp-48) 64 = ExitFile.writePC

theorem OutputCall.closeSaved {c parent outer inner first v u} (packet : OutputCall c parent outer inner first v u)
    (start : StaticStart c parent) : CloseSaved c parent outer inner.mem := by
  let h := packet.entry
  let outerMem := ExitFile.pushed outer
  have push := ExitFile.pushFrame outer
  have link : KeptBytes (ExitFile.pushed outer) inner.mem [(ExitFile.childSlot outer,8)] := by
    rw [packet.writer.memory]; exact KeptBytes.store _ _ _
  have keep (i : Fin 3) (hi : i.val≤1) :
      memLoad inner.mem (slot outer i) 64 = memLoad (ExitFile.pushed outer) (slot outer i) 64 := by
    apply link.load (push.readable (h.stack.read i)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' push.space (h.stack.apart i 2 (by intro eq; subst i; contradiction))
  have rd : Readable outer.mem outer.rsp 8 := by simpa [slot] using h.stack.read 0
  have old : memLoad (ExitFile.pushed outer) outer.rsp 64 = outer.ret :=
    memLoad_memStore_apart_kernel outer.mem _ rd.1 (by simpa [slot] using h.stack.apart 0 1 (by decide))
  have bx : memLoad (ExitFile.pushed outer) (outer.rsp-8) 64 = word outer.args 3 :=
    memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.room.write
  have file : FileRep inner.mem (ExitFile.fp outer) .stdout := h.fp ▸ packet.memory.file (.inl rfl) start.stdout
  have guard := packet.writer.guard (push.writable (show Writable code outer.mem (ExitFile.childSlot outer) 8 from h.stack.write 2 (by decide)))
  change memLoad inner.mem inner.rsp 64 = _ at guard
  refine ⟨packet.area,packet.memory.view,packet.memory.file (.inr rfl) start.stderr,
    ⟨file.readable,file.writable,fun x y _ _ => packet.area.window.injective x y trivial trivial⟩,
    file.noPendingRead (.inl rfl),?_,packet.stack ▸ guard⟩
  exact ⟨link.readable (push.readable (h.stack.read 1)),(keep 1 (by decide)).trans bx,
    link.readable (push.readable rd),(by simpa [slot] using keep 0 (by decide) : memLoad inner.mem outer.rsp 64 = memLoad (ExitFile.pushed outer) outer.rsp 64).trans old,by rw [h.returnPC]; decide⟩

theorem CloseSaved.kept {c parent outer m k} (h : CloseSaved c parent outer m) (start : StaticStart c parent)
    (sp : outer.rsp=c.rsp-32) (fp : ExitFile.fp outer=stdout) (fr : WriterKept c.rsp m k) :
    CloseSaved c parent outer k := by
  have area := h.area.kept fr
  have stack (i : Nat) (le : i≤48) := fr.load (c.rsp-BitVec.ofNat 64 i) 64 (.stack i le (by omega) rfl)
  have save : outer.rsp-8=c.rsp-40 := by rw [sp,BitVec.sub_sub]; rfl
  have saved : parent.rsp-8=c.rsp-24 := by rw [start.sp,BitVec.sub_sub]; rfl
  have right : Musl.Stdio.Exit.View parent [] k := by
    refine ⟨fr.space.trans h.view.space,?_⟩
    intro p member low
    apply Eq.trans _ (h.view.load p member low)
    rcases List.mem_append.mp member with st | ext
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at st
      rcases st with rfl | rfl
      · rw [start.sp]; exact stack 16 (by decide)
      · rw [saved]; exact stack 24 (by decide)
    · change p ∈ ([0x4177c0,0x417108,0x417208,0x417008] : List Ptr) at ext
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ext
      rcases ext with rfl|rfl|rfl|rfl <;> exact fr.load _ 64 (.fixed (by decide) (by static_away))
  have errField (off bits : Nat) (bound : off+bits/8≤Musl.Stdio.fileBytes) (pos : 0<bits/8) :
      field k Musl.Stdio.stderr off bits = field m Musl.Stdio.stderr off bits := by
    apply fr.load
    have addr := toNat_add_ofNat h.stderr.readable.1 (by omega : off<Musl.Stdio.fileBytes)
    exact Watched.fixedPart (a:=Musl.Stdio.stderr) (n:=Musl.Stdio.fileBytes) (by decide) (by static_away)
      (by rw [addr]; omega) (by rw [addr]; omega)
  have err := h.stderr.ofFieldsWithFlags fr.space (by rw [errField 0 32 (by decide) (by decide)]; exact h.stderr.flags)
    (fun off bits fits => errField off bits fits.2.2 fits.2.1)
  refine ⟨area,right,err,WriteRequest.fileAccessOfSpace h.access fr.space,?_,?_,(stack 48 (by decide)).trans h.link⟩
  · unfold ExitFile.consumed; rw [fp]
    have before := h.consumed; unfold ExitFile.consumed at before; rw [fp] at before
    exact (fr.load (stdout+8) 64 (.fixed (by decide) (by static_away))).trans
      (before.trans (fr.load (stdout+16) 64 (.fixed (by decide) (by static_away))).symm)
  · refine ⟨Musl.Stdio.Exit.readableOfSpace fr.space h.footer.readBx,?_,Musl.Stdio.Exit.readableOfSpace fr.space h.footer.readTag,?_,h.footer.low⟩
    · rw [save]; exact (stack 40 (by decide)).trans (save ▸ h.footer.bx)
    · rw [sp]; exact (stack 32 (by decide)).trans (sp ▸ h.footer.tag)

end ProvableZdr.Llama2c.Main.Exit
