import ProvableZdr.Llama2c.ReadCheckpoint.HeaderGeometry
import ProvableZdr.Llama2c.Musl.Stdio.FreadRegularInv

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

namespace RegularFileRoom
variable {c : Call} {above : Nat} {kind : Musl.Stdio.FileKind} (h : RegularFileRoom c above kind)
include h

/-- Separation of the read destination from every save, callback scratch
    word and the complete stream allocation, expressed as natural addresses. -/
theorem destGaps :
    ((Fread.dst c).toNat+(Fread.size c).toNat≤c.rsp.toNat-2208 ∨ c.rsp.toNat+8≤(Fread.dst c).toNat) ∧
    ((Fread.dst c).toNat+(Fread.size c).toNat≤(Fread.fp c).toNat ∨ (Fread.fp c).toNat+1264≤(Fread.dst c).toNat) := by
  have s := h.destStack
  change (Fread.dst c).toNat+(Fread.size c).toNat≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+2216≤(Fread.dst c).toNat at s
  rw [h.window.base] at s
  exact ⟨by have := h.window.low; omega,h.destFile⟩

/-- The FILE allocation is outside all the fread and callback stack slots. -/
theorem stackFile {k n : Nat} (depth : k ≤ 2208) (fit : n ≤ k+above) :
    Apart c.mem (c.rsp-BitVec.ofNat 64 k) n (Fread.fp c) Musl.Stdio.fileBytes := h.toFreadFileRoom.stackFile depth fit

theorem modeRoom {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ModeRoom c m := h.toFreadFileRoom.modeRoom view

theorem modeFrame {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ApartFrame c m (Fread.modeWrites c) := h.toFreadFileRoom.modeFrame view

end RegularFileRoom

namespace HeaderRoom
variable {c : Call} {above : Nat} (h : HeaderRoom c above)
include h

theorem destApart {p n} (out : Outside c.rsp 2208 above p n) :
    NumDisjoint (p,n) (Fread.dst c,(Fread.size c).toNat) := by
  have lo := h.destLow; have hi := h.destHigh
  change p.toNat+n≤(Fread.dst c).toNat ∨ (Fread.dst c).toNat+(Fread.size c).toNat≤p.toNat
  rcases out.2 with left|right <;> omega

theorem staticDest (below : dataBase+dataLen≤c.rsp.toNat-2208) :
    NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat) := by
  left; change dataBase+dataLen≤(Fread.dst c).toNat; have := h.destLow; omega

theorem stackFile {k n : Nat} (depth : k ≤ 2208) (fit : n ≤ k+above) :
    Apart c.mem (c.rsp-BitVec.ofNat 64 k) n (Fread.fp c) Musl.Stdio.fileBytes :=
  h.regularRoom.stackFile depth fit

theorem modeRoom {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ModeRoom c m :=
  h.regularRoom.modeRoom view

theorem modeFrame {m : KernelData} (view : Memory.space m=Memory.space c.mem) :
    Fread.ApartFrame c m (Fread.modeWrites c) :=
  h.regularRoom.modeFrame view

end HeaderRoom
end ProvableZdr.Llama2c.ReadCheckpoint
