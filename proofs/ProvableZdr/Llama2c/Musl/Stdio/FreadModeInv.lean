import ProvableZdr.Llama2c.Musl.Stdio.FreadModeState
import ProvableZdr.Llama2c.Musl.Stdio.RegularChange
import ProvableZdr.Llama2c.Musl.Stdio.FreadDispatch

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev modePhysical (c : Call) : List Range :=
  [(childSlot c,8),(childSlot c-8,8),(fp c+136,4),(fp c+56,8),(fp c+32,16),(fp c+8,16)]

theorem ModeResult.exactFrame {c m o} (h : ModeResult c m o) : KeptBytes m o.store (modePhysical c) := by
  obtain ⟨inner,mem,sp,ptr,_,post⟩ := h.call
  have store := post.2.1
  change o.store=Toread.resetInput (Toread.clearOutput (Toread.setMode inner (word inner.args 7)) (word inner.args 7)) (word inner.args 7) at store
  rw [ptr] at store
  let p := fp c
  let mode := memLoad inner.mem (p+136) 32
  let a := Toread.setMode inner p
  let b := memStore a (p+56) (0 : BitVec 64)
  let d := Toread.clearOutput a p
  let last := memLoad d (p+96) 64 + memLoad d (p+88) 64
  have link : KeptBytes m inner.mem [(childSlot c,8)] := mem ▸ KeptBytes.store _ _ _
  have save : KeptBytes inner.mem (Toread.push inner) [(childSlot c-8,8)] := by
    rw [←sp]; exact KeptBytes.store _ _ _
  have ma := KeptBytes.store (Toread.push inner) (p+136) ((mode-1) ||| mode)
  have wb := KeptBytes.store a (p+56) (0 : BitVec 64)
  have wd := KeptBytes.store b (p+32) (0 : BitVec 128)
  have wi := KeptBytes.store d (p+8) (Towrite.writePair last last)
  rw [store]; exact (((((link.trans save).trans ma).trans wb).trans wd).trans wi)

theorem ModeResult.preserve {c m o s H files phase} (h : ModeResult c m o) (room : ModeRoom c m)
    (inv : StdioInv s (FileHeap.owns H) files phase m) (g : RegularRetained m (fp c) files (modePhysical c)) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  have f := h.exactFrame
  exact preserveRegular inv g f.space (.kept f) (fun _ _ => f.load) (fun rep => (h.stream room rep).1)

theorem DataChild.preserve {c n v m inner s H files phase} (h : DataChild c n v m inner)
    (inv : StdioInv s (FileHeap.owns H) files phase m) (file : FileAccess m (fp c))
    (link : Apart m (childSlot c) 8 (fp c) fileBytes) (g : RegularRetained m (fp c) files [(childSlot c,8)]) :
    StdioInv s (FileHeap.owns H) files phase inner.mem := by
  have fr : KeptBytes m inner.mem [(childSlot c,8)] := h.memory ▸ KeptBytes.store _ _ _
  apply preserveRegular inv g fr.space (.kept fr) (fun _ _ => fr.load)
  intro kind rep
  have same (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤fileBytes) :
      field inner.mem (fp c) off bits=field m (fp c) off bits := by
    apply fr.load (file.readAt off _ hi lo).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (file.apartFrame link off _ hi lo).symm
  apply rep.ofFieldsWithFlags fr.space
  · rw [same 0 32 (by decide) (by decide)]; exact rep.flags
  · intro off bits bound; exact same off bits bound.2.1 bound.2.2

end ProvableZdr.Llama2c.Musl.Stdio.Fread
