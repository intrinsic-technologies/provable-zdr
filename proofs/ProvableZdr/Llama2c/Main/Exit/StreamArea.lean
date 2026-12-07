import ProvableZdr.Llama2c.Main.Exit.StaticCells

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Musl.Stdio Exit.History Llama2c.Calls

/-- Stack window and physical TLS cells used by each error return. -/
structure StreamArea (rsp : Ptr) (m : KernelData) : Prop where
  window : Window m rsp 32712 56
  floor : 0x419000 ≤ rsp.toNat-32712
  tls : Tls m 0x418078 rsp 32712 56
  word : memLoad m 0x418078 64 = 0x418078

theorem StreamArea.errno {rsp m} (a : StreamArea rsp m) : Musl.errnoSlot m 0x418078 = 0x4180ac := by
  unfold Musl.errnoSlot; rw [a.word]; rfl

theorem StreamArea.memory {rsp m k} (a : StreamArea rsp m)
    (space : k.currentSpace? = m.currentSpace?) (back : k.backing = m.backing) : StreamArea rsp k := by
  have hs : Memory.space k = Memory.space m := congrArg (·.getD {}) space
  have held := (Musl.memLoad_of_memory space back 0x418078 64).trans a.word
  have addr : Musl.errnoSlot k 0x418078 = Musl.errnoSlot m 0x418078 := by
    unfold Musl.errnoSlot; rw [held,a.word]
  refine ⟨a.window.of_space hs,a.floor,⟨Musl.Stdio.Exit.readableOfSpace hs a.tls.fsRead,a.tls.fsOut,?_,?_⟩,held⟩
  · rw [addr]; exact Musl.Stdio.Exit.writableOfSpace hs a.tls.errnoWrite
  · rw [addr]; exact a.tls.errnoOut

theorem stdinArea {l : Launch} {s c parent v inner} (here : Here Concrete.carry l .exit s)
    (site : HookAdmission s c) (start : StaticStart c parent)
    (child : Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner) :
    StreamArea c.rsp (ExitFile.pushed inner) := by
  obtain ⟨window,floor,tls,_,_⟩ := errnoAtCut here site
  obtain ⟨word,win,th⟩ := tlsWordAfterHooks window floor tls start.frame
  have frame := stdinScratch start child
  have inside (w : Range) (hw : w ∈ Musl.Stdio.Exit.scratch parent) : InWindow c.rsp 32712 56 w := by
    obtain ⟨i,member,rfl⟩ := List.mem_map.mp hw
    exact ⟨16+8*i.val,by have := i.isLt; omega,by dsimp; omega,slotAt start.sp i⟩
  exact ⟨win.of_space frame.space,floor,th.kept win frame inside,
    (win.loadOut frame inside th.fsOut).trans word⟩

end ProvableZdr.Llama2c.Main.Exit
