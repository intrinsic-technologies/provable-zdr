import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic
import ProvableZdr.Mallocng.ScratchDepth.DedicatedFrame

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Mallocng ScratchDepth

/-- Follow fdopen block 3 from the first FILE malloc's physical output.
    Null and initialized FILE outcomes retain the exact paid heap. -/
theorem checkpointFdopenInit {a : Fdopen.Context} {v mid J}
    (ready : Fdopen.TimerReady a) (live : OpenEntry.Live a.caller true v)
    (df : v[22] = a.caller.args[22])
    (tight : HeapPost (a.heap v) mid J 720)
    (result : (word mid.values 0 = 0 ∧ J.allocs = a.H.allocs) ∨
      NewAlloc a.E mid.store a.H J (word mid.values 0) 1264) :
    ∃ o, ExecWithin image 263 (Fdopen.block 3 Fn.__fdopen.b3 mid.values mid.store) o ∧
      a.caller.Returns o ∧ DescriptorIs o.store a.kind.fd (.file a.inode) ∧ Fdopen.InitializedAt a mid o J := by
  have native := ready.heap v live df
  have f := tight.frame
  have larger := widen_frame (c := a.heap v) (small := 720) (large := stackScratch)
    (m := mid.store) (H := J) ⟨f.mappings,f.bytes,f.files,f.kernel⟩ native.stack.1 (by decide)
  have wide : HeapPost (a.heap v) mid J :=
    {tight with frame := ⟨larger.mappings,larger.bytes,larger.files,larger.kernel⟩}
  obtain ⟨b,mem⟩ := (StackWords.save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem).eq
  have old : DescriptorIs (a.heap v).call.mem a.kind.fd (.file a.inode) := by
    change DescriptorIs (StackWords.save _ _ _) _ _; rw [mem]; exact ready.opened
  apply Fdopen.initializeAt ready live wide (OpenLookup.allocatedAcrossHeap wide.frame old)
  refine result.imp_right ?_
  intro fresh
  have got := FileHeap.Storage.ofNewAlloc tight ready.codeEq fresh
  exact ⟨got.1,got.2,fresh.2.1⟩

end ProvableZdr.Llama2c.ReadCheckpoint
