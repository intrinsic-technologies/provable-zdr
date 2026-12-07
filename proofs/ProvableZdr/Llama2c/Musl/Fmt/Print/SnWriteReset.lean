import ProvableZdr.Llama2c.Musl.Fmt.Print.SnWriteEntry

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore

abbrev snReset (m : KernelData) (file dst buf : BitVec 64) :=
  memStore (memStore (memStore m dst 0#8) (file+56#64) buf) (file+40#64) buf

theorem snResetFrame (m : KernelData) (file dst buf : BitVec 64) :
    KeptBytes m (snReset m file dst buf) [(dst,1),(file+56#64,8),(file+40#64,8)] :=
  (KeptBytes.store m dst 0#8).trans ((KeptBytes.store _ (file+56#64) buf).trans (KeptBytes.store ..))

/-- The NUL at the new cursor survives the two FILE writes. Both cursors
again point at the installed buffer, so no pending bytes remain. -/
theorem snResetFields {m f dst buf} (file : Region m f 232) (out : Region m dst 1)
    (apart : Apart m dst 1 f 232) :
    memLoad (snReset m f dst buf) dst 8=0 ∧ field (snReset m f dst buf) f 56 64=buf ∧
      field (snReset m f dst buf) f 40 64=buf := by
  have low := out.low
  have left := file.apartOut apart 56 8 (by decide) (by decide)
  have right := file.apartOut apart 40 8 (by decide) (by decide)
  have skip {k : KernelData} (hs : Memory.space k=Memory.space m) {a : BitVec 64} (sep : Apart m dst 1 a 8) :
      memLoad (memStore k a buf) dst 8=memLoad k dst 8 :=
    memLoad_memStore_apart_kernel _ _ low (Apart.of_space' hs sep)
  refine ⟨?_,?_,?_⟩
  · unfold snReset
    rw [skip (by simp only [space_memStore]) right,skip (by simp only [space_memStore]) left]
    exact memLoad_memStore_kernel code m dst (by decide) (by decide) _ out.write
  · unfold field snReset; scan_simp [file.hitL,file.skipL]
  · unfold field snReset; scan_simp [file.hitL]

/-- The five saved registers and guarded return slot lie apart from the
FILE fields and the output cursor. -/
theorem snResetSlots {c S m f dst buf} (slots : SnSlots c S m) (stack : Region m S 56) (file : Region m f 232)
    (fileAway : Apart m S 56 f 232) (dstAway : Apart m S 56 dst 1) : SnSlots c S (snReset m f dst buf) := by
  have frame := snResetFrame m f dst buf
  have away (a : BitVec 64) (fit : a.toNat+8≤56) (w : Range)
      (hw : w∈[(dst,1),(f+56#64,8),(f+40#64,8)]) : Apart m (S+a) 8 w.1 w.2 := by
    have e : (S+a).toNat=S.toNat+a.toNat := by
      simpa only [Scan.ofNat_toNat64] using toNat_add_ofNat stack.low (by omega : a.toNat<56)
    have full : Apart m S 56 w.1 w.2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl
      · exact dstAway
      · exact file.apartOut fileAway 56 8 (by decide) (by decide)
      · exact file.apartOut fileAway 40 8 (by decide) (by decide)
    exact (full.symm.sub stack.low (by omega) (by omega)).symm
  have load (a : BitVec 64) (ok : a.toNat+8≤56) : memLoad (snReset m f dst buf) (S+a) 64=memLoad m (S+a) 64 :=
    frame.load (stack.rdL (a:=a) rfl ⟨ok,by decide⟩).1 (away a ok)
  exact ⟨(load 48 (by decide)).trans slots.ret,(load 40 (by decide)).trans slots.r14,(load 32 (by decide)).trans slots.r13,
    (load 24 (by decide)).trans slots.r12,(load 16 (by decide)).trans slots.rbp,(load 8 (by decide)).trans slots.rbx⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
