import ProvableZdr.Llama2c.Musl.Stdio.StdoutInv
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileKeep
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

namespace WriterCase

def Persistent : (first : Bool) → Activation first → Session → List OpenFileSlot → Prop
  | false,a => WriteRequest.Persistent a
  | true,a => StdoutWrite.Persistent a

theorem preserve {first a s H files phase o rs} (r : ready first a) (post_ : post first a o rs) (g : Persistent first a s files)
    (inv : StdioInv s (FileHeap.owns H) files phase (caller first a).mem)
    (room : written s (caller first a).mem+pending (caller first a).mem stdout+pending (caller first a).mem stderr+
      (word (caller first a).args 2).toNat≤Spec.Llama2c.outMax) : StdioInv s (FileHeap.owns H) files phase o.store := by
  cases first
  · exact WriteRequest.Post.preserve post_ r g inv room
  · exact StdoutWrite.Post.preserve post_ r g inv room

end WriterCase

namespace ExitFile

def WriterRoom (c : Call) (s : Session) (files : List OpenFileSlot) : Mode → Prop
  | .drained => True
  | .pending first => ∀ v a, Live c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
      WriterCase.ready first a → WriterCase.Persistent first a s files

/-- Both flush callbacks pass zero new bytes. The existing invariant covers
the complete output budget even when a dirty FILE is visited at exit. -/
theorem Result.preserve {c mode o rs s H files phase} (h : Result c o rs mode)
    (save : StackApart c.mem files [(c.rsp-8,8)]) (link : StackApart c.mem files [(childSlot c,8)])
    (writer : WriterRoom c s files mode) (inv : StdioInv s (FileHeap.owns H) files phase c.mem) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  have saved := inv.afterStack (pushFrame c) save
  cases mode with
  | drained => rw [h.2]; exact saved
  | pending first =>
    obtain ⟨_,v,a,mid,live,child,ready,post,store⟩ := h
    have frame : KeptBytes (pushed c) (WriterCase.caller first a).mem [(childSlot c,8)] := by
      rw [child.memory]; exact KeptBytes.store _ _ _
    have atWriter := saved.afterStack frame (link.restrict (pushFrame c).space (fun _ h => h))
    rw [store]
    apply WriterCase.preserve ready post (writer v a live child ready) atWriter
    rw [child.count]; exact atWriter.budget

end ExitFile
end ProvableZdr.Llama2c.Musl.Stdio
