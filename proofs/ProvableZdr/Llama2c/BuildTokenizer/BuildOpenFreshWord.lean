import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenFileWords

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
attribute [local irreducible] X86Proofs.memLoad X86Proofs.memStore
set_option maxRecDepth 6000

/-- Preparing the temporary buffer preserves the nearby libc line-buffer field. -/
theorem openFreshLbf {vf : Call} {k rsp} (w : Window k rsp 32712 56) (floor : 0x419000≤rsp.toNat-32712)
    (sp : vf.rsp=rsp-1280) (file : Vfprintf.stream vf=stderr) :
    field (Vfprintf.freshMem .temporary vf k) stderr 144 32=field k stderr 144 32 := by
  have frame := (KeptBytes.store k (Vfprintf.stream vf) (memLoad k (Vfprintf.stream vf) 32 &&& 0xffffffdf)).trans (Vfprintf.installFrame vf k)
  have outside : Outside rsp 32712 56 (stderr+144) 4 := ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩
  have err : Vfprintf.errSlot vf=rsp-BitVec.ofNat 64 1676 := by unfold Vfprintf.errSlot Vfprintf.base; rw [sp]; bv_omega
  have old : Vfprintf.oldBuffer vf=rsp-BitVec.ofNat 64 1664 := by unfold Vfprintf.oldBuffer Vfprintf.base; rw [sp]; bv_omega
  have slot : Vfprintf.coreSlot vf=rsp-BitVec.ofNat 64 1696 := by unfold Vfprintf.coreSlot Vfprintf.base; rw [sp]; bv_omega
  apply frame.load (by decide)
  intro r hr
  simp only [Vfprintf.installWrites,Vfprintf.tempTailWrites,Towrite.writes,Towrite.windowWrites,Towrite.markedWrites,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,file,err,old,slot] at hr
  rcases hr with h|h <;> repeat' first | obtain rfl := h | rcases h with h|h
  all_goals first
    | exact w.injective.apart (by decide) (by decide) (.inr (by decide))
    | exact w.outApart outside ⟨1676,by decide,by dsimp only; decide,rfl⟩
    | exact w.outApart outside ⟨1664,by decide,by dsimp only; decide,rfl⟩
    | exact w.outApart outside ⟨1696,by decide,by dsimp only; decide,rfl⟩

open Fwritex in
/-- An active fitting writer preserves FILE.lbf through its pushes,
    copy, cursor update and return, including a zero-byte copy. -/
theorem openWriterLbf {c o} (room : Fwritex.FittingRoom c) (post : Fwritex.FittingPost c o) (active : Fwritex.limit c≠0) :
    field o.store (Fwritex.fp c) 144 32=field c.mem (Fwritex.fp c) 144 32 := by
  have copy : field o.store (fp c) 144 32=field (setup c) (fp c) 144 32 := by
    have moved := (setupFrame c).space
    have file := WriteRequest.fileAccessOfSpace room.entry.file moved
    apply post.copy.frame.load (file.readAt 144 4 (by decide) (by decide)).1
    intro r hr
    simp only [copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact (file.apartFrame (Apart.of_space' moved (room.entry.apart 6)) 144 4 (by decide) (by decide)).symm
    · exact (file.apartFrame (Apart.of_space' moved room.buffer) 144 4 (by decide) (by decide)).symm
    · exact file.apartAt 144 4 40 8 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
  rw [Fwritex.setup,ite_eq_right active] at copy
  exact copy.trans (Fwritex.pushedField room.entry 144 32 (by decide) (by decide))

end ProvableZdr.Llama2c.BuildTokenizer.Build
