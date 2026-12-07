import ProvableZdr.Llama2c.ReadCheckpoint.ExitLayout
import ProvableZdr.Llama2c.ReadCheckpoint.ShortEntry

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Calls Mallocng
open ProvableZdr.Llama2c.Exit.History

/-- The FILE windows that setup must preserve on stdin and stdout. The
    remaining windows follow from the concrete input's EOF and FileRep. -/
structure StaticExitWindows (m : KernelData) : Prop where
  input : ExitFile.consumed m stdin
  output : ExitFile.drained m stdout

theorem shortExitReady {c q} (short : ShortEntry q c) (cells : ExitCells c.mem)
    (static : StaticExitWindows c.mem) :
    ∃ H files, ProvableZdr.Llama2c.ExitReady ⟨c,q.session,H,files,q.phase⟩ := by
  obtain ⟨⟨H,p,size,live,empty⟩,codeOne,unarmed⟩ := short
  let x : ExitCtx := ⟨c,q.session,H,[⟨p,.checkpoint⟩],q.phase⟩
  have window := live.heap.window
  have separated (f : OpenFileSlot) (member : f∈x.files) (addr : Ptr) (n : Nat)
      (foreign : FileHeap.Foreign q.E addr n) : NumDisjoint (addr,n) (f.ptr,Musl.Stdio.fileBytes) := by
    obtain rfl := List.mem_singleton.mp member
    exact StdioLayout.fileApart live.heap.inv live.owned foreign
  obtain ⟨entry,stack⟩ := exitLayout (x:=x) window live.layout live.fsEq live.heap.errno cells separated live.stdio
  refine ⟨H,x.files,live.stdio,?_,.inr (by rw [codeOne]; rfl),entry,window.readAt (k:=1024) (n:=1024) (by decide) (Nat.le_add_right ..),
    window.writeAt (k:=1024) (by decide) (by decide),stack,unarmed⟩
  intro target represented
  obtain ⟨kind,rep⟩ := Musl.Stdio.Exit.representedFile live.stdio represented
  refine ⟨fileAccessOf rep window.injective,?_⟩
  rcases represented with rfl|rfl|rfl|⟨f,member,rfl⟩
  · exact ⟨live.stdio.staticIn.noPendingWrite (by decide) (by decide),static.input⟩
  · exact ⟨static.output,live.stdio.staticOut.noPendingRead (.inl rfl)⟩
  · exact ⟨(stderrBounds live.stdio.staticErr).1,live.stdio.staticErr.noPendingRead (.inr rfl)⟩
  · obtain rfl := List.mem_singleton.mp member
    exact ⟨(live.stdio.heapFiles _ (List.mem_singleton_self _)).2.2.1.noPendingWrite (by decide : FileKind.checkpoint≠.stdout) (by decide : FileKind.checkpoint≠.stderr),empty⟩

end ProvableZdr.Llama2c.ReadCheckpoint
