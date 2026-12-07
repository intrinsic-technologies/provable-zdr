import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFrame
import ProvableZdr.Llama2c.Musl.Stdio.WriteFileFields

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure TemporaryWindow (c : Call) (m : KernelData) : Prop where
  buffer : field m (stream c) 88 64=scratchBuffer c
  size : field m (stream c) 96 64=80
  bounds : WriteBounds (scratchBuffer c) (field m (stream c) 56 64) (field m (stream c) 40 64) (field m (stream c) 32 64) 80
  rpos : field m (stream c) 8 64=0
  rend : field m (stream c) 16 64=0

theorem FlushAt.field {c mid inner} (sub : FlushAt c mid inner) (f : FileAccess mid.store (stream c))
    (away : Apart mid.store (coreSlot c) 8 (stream c) fileBytes) (off bits : Nat) (hi : off+bits/8≤fileBytes) (nz : 0<bits/8) :
    field inner.mem (stream c) off bits=field mid.store (stream c) off bits := by
  have fr : KeptBytes mid.store inner.mem [(coreSlot c,8)] := sub.memory ▸ KeptBytes.store _ _ _
  apply fr.load (f.readAt off _ hi nz).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw; exact (f.apartFrame away off _ hi nz).symm

theorem TemporaryWindow.linked {c mid inner} (win : TemporaryWindow c mid.store) (sub : FlushAt c mid inner)
    (f : FileAccess mid.store (stream c)) (away : Apart mid.store (coreSlot c) 8 (stream c) fileBytes) : TemporaryWindow c inner.mem := by
  have keep := sub.field f away
  constructor
  all_goals
    first | rw [keep 88 64 (by decide) (by decide)]; exact win.buffer
          | rw [keep 96 64 (by decide) (by decide)]; exact win.size
          | rw [keep 56 64 (by decide) (by decide),keep 40 64 (by decide) (by decide),keep 32 64 (by decide) (by decide)]; exact win.bounds
          | rw [keep 8 64 (by decide) (by decide)]; exact win.rpos
          | rw [keep 16 64 (by decide) (by decide)]; exact win.rend

theorem undoOther {c m} (f : FileAccess m (stream c)) (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes)
    (we : off+bits/8≤32 ∨ 48≤off) (wb : off+bits/8≤56 ∨ 64≤off) (buf : off+bits/8≤88 ∨ 104≤off) :
    field (unbuffer c m) (stream c) off bits=field m (stream c) off bits := by
  apply (unbufferFrame c m).load (f.readAt off _ hi nz).1
  intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · apply f.apartAt off _ 96 8 hi (by decide) nz (by decide); omega
  · exact f.apartAt off _ 56 8 hi (by decide) nz (by decide) wb
  · apply f.apartAt off _ 88 8 hi (by decide) nz (by decide); omega
  · exact f.apartAt off _ 32 16 hi (by decide) nz (by decide) we

theorem restoreOther {c m} (f : FileAccess m (stream c)) (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes) (lo : 4≤off) :
    field (restored c m) (stream c) off bits=field m (stream c) off bits := by
  apply (KeptBytes.store m (stream c) _).load (f.readAt off _ hi nz).1
  intro w hw; obtain rfl := List.mem_singleton.mp hw
  simpa using f.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr lo)

theorem TempReadClosed {c mid a o rs} (sub : FlushAt c mid a.caller) (h : TemporaryWindow c a.caller.mem)
    (ready : WriteRequest.Ready a) (post : WriteRequest.Post a o rs)
    (away : ∀ q∈WriteRequest.errnoRanges a.caller, Apart a.caller.mem (stream c) fileBytes q.1 q.2) :
    ∀ off∈[8,16], field (restored c (unbuffer c o.store)) (stream c) off 64=0 := by
  have fp : WriteRequest.file a.caller=stream c := sub.file
  have f := ready.input.access; rw [fp] at f
  have out := WriteRequest.fileAccessOfSpace f (post.boundary ready).2.1
  have undo := WriteRequest.fileAccessOfSpace out (unbufferFrame c o.store).space
  intro off where_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at where_
  have hi : off+8≤fileBytes := by rcases where_ with rfl|rfl <;> decide
  have keep := post.readField ready off where_ (fun q hq => by rw [fp]; exact (f.apartFrame (away q hq).symm off 8 hi (by decide)).symm)
  rw [fp] at keep
  rcases where_ with rfl|rfl
  · exact (restoreOther undo 8 64 (by decide) (by decide) (by decide)).trans
      ((undoOther out 8 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (keep.trans h.rpos))
  · exact (restoreOther undo 16 64 (by decide) (by decide) (by decide)).trans
      ((undoOther out 16 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (keep.trans h.rend))

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
