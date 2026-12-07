import ProvableZdr.Llama2c.ReadCheckpoint.ExitResources
import ProvableZdr.Llama2c.ReadCheckpoint.ShortExit

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng
open ProvableZdr.Llama2c.Exit.History

theorem ExitMemoryFrame.cells {m k} (frame : ExitMemoryFrame m k) (cells : ExitCells m)
    (process : ∀ t, CallsTaskEntry k t → LinuxUserProofs.VM.ExitReady k t) : ExitCells k := by
  obtain ⟨fini,lock,tid,_⟩ := cells
  rw [exitLockAddress] at lock
  have array := fini.array
  have weak := fini.weak
  refine ⟨⟨⟨frame.read _ 64 (by decide) array.1,(frame.words _ _ (by decide) array.1).trans array.2⟩,
    ⟨frame.read _ 64 (by decide) weak.1,(frame.words _ _ (by decide) weak.1).trans weak.2⟩,
    frame.flag fini.flag.1,frame.flagWrite fini.flag.2⟩,
    ?_,
    ⟨frame.read _ 32 (by decide) tid.1,?_⟩,process⟩
  · rw [exitLockAddress]
    exact ⟨frame.read _ 32 (by decide) lock.1,frame.lock lock.2.1,(frame.words _ 32 (by decide) lock.1).trans lock.2.2⟩
  · exact fun zero => tid.2 ((frame.words _ 32 (by decide) tid.1).symm.trans zero)

theorem ExitMemoryFrame.windows {m k s owns files phase} (frame : ExitMemoryFrame m k)
    (inv : StdioInv s owns files phase m) (windows : StaticExitWindows m) : StaticExitWindows k := by
  have source (p : Ptr) (kind) (rep : FileRep m p kind) (off : Nat) (fit : off+8≤232)
      (member : (p+BitVec.ofNat 64 off,64)∈exitWords) : field k p off 64=field m p off 64 := by
    have rd := rep.readable.sub (b:=p+BitVec.ofNat 64 off) (k:=8)
    apply frame.words _ _ member
    apply rd <;> rw [toNat_add_ofNat rep.readable.1 (by omega : off<232)]
    · omega
    · change p.toNat+off+8≤p.toNat+232; omega
  exact ⟨(source _ _ inv.staticIn 8 (by decide) (by decide)).trans
      (windows.input.trans (source _ _ inv.staticIn 16 (by decide) (by decide)).symm),
    (source _ _ inv.staticOut 40 (by decide) (by decide)).trans
      (windows.output.trans (source _ _ inv.staticOut 56 (by decide) (by decide)).symm)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
