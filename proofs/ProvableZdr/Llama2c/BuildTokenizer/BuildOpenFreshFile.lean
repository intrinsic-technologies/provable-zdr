import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenTimer

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt Musl.Fmt.Print Musl.Fmt.Scan Llama2c.Calls
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 8192

/-- Every store of vfprintf's temporary-buffer setup, the __towrite call and the core link. -/
abbrev freshWrites (v : Call) : List Range := [(Vfprintf.stream v,4),(Vfprintf.errSlot v,4),
  (Vfprintf.stream v+96,8),(Vfprintf.stream v+56,8),(Vfprintf.oldBuffer v,8),(Vfprintf.stream v+88,8),
  (Vfprintf.stream v+32,16),(Vfprintf.coreSlot v,8)]++Towrite.writes (Vfprintf.stream v)++[(Vfprintf.coreSlot v,8)]

theorem freshFoot (v : Call) (m : KernelData) :
    KeptBytes m (Vfprintf.freshMem .temporary v m) (freshWrites v) := by
  have clear := (KeptBytes.store m (Vfprintf.stream v) (memLoad m (Vfprintf.stream v) 32 &&& 0xffffffdf)).trans
    (KeptBytes.store (Vfprintf.cleared v m) (Vfprintf.errSlot v) (Vfprintf.oldError v m))
  exact (((clear.trans (Vfprintf.temporaryFrame v _)).trans (KeptBytes.store _ _ _)).trans
    (Towrite.frame _ _)).trans (KeptBytes.store _ _ _)

/-- The stderr FILE right after vfprintf enables its 80-byte temporary buffer:
    an empty write window on that buffer, an empty read window, the cleared
    error flag, and the saved original buffer pointer. -/
theorem openFresh {v : Call} {B : Ptr} {m : KernelData} (sep : Sep m B 1328 (Vfprintf.stream v) 232)
    (vsp : v.rsp=B+808#64) :
    field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 56 64=B+512#64 ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 40 64=B+512#64 ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 32 64=80#64+(B+512#64) ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 88 64=B+512#64 ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 96 64=80#64 ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 8 64=0 ∧
      field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 16 64=0 ∧
      memLoad (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) 32=(memLoad m (Vfprintf.stream v) 32 &&& 0xffffffdf) ∧
      memLoad (Vfprintf.freshMem .temporary v m) (B+424#64) 64=field m (Vfprintf.stream v) 88 64 := by
  have fr := sep.left
  have f := sep.right
  have base : Vfprintf.base v=B+400#64 := by unfold Vfprintf.base; rw [vsp]; bv_omega
  have link : Vfprintf.coreSlot v=B+392#64 := by unfold Vfprintf.coreSlot; rw [base]; bv_omega
  have old : Vfprintf.oldBuffer v=B+424#64 := by unfold Vfprintf.oldBuffer; rw [base]; bv_omega
  have err : Vfprintf.errSlot v=B+412#64 := by unfold Vfprintf.errSlot; rw [base]; bv_omega
  have buffer : Vfprintf.scratchBuffer v=B+512#64 := by unfold Vfprintf.scratchBuffer; rw [base]; bv_omega
  let pre := Towrite.markMode (Vfprintf.modeLink .temporary v (Vfprintf.flagsSaved v m)) (Vfprintf.stream v)
  have preSpace : Memory.space pre=Memory.space m := by
    simp only [pre,Towrite.markMode,Vfprintf.modeLink,Vfprintf.modeBefore,Vfprintf.temporary,Vfprintf.flagsSaved,
      Vfprintf.cleared,space_memStore]
  have bufPre : field pre (Vfprintf.stream v) 88 64=B+512#64 := by
    unfold pre Towrite.markMode Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared field
    scan_simp [link,old,err,buffer,fr.skipL,fr.hitL,f.skipL,f.hitL,f.skipA0L,sep.out,sep.outB0,sep.symm.out,sep.symm.outB0]
  have sizePre : field pre (Vfprintf.stream v) 96 64=80#64 := by
    unfold pre Towrite.markMode Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared field
    scan_simp [link,old,err,buffer,fr.skipL,fr.hitL,f.skipL,f.hitL,f.skipA0L,sep.out,sep.outB0,sep.symm.out,sep.symm.outB0]
  let cleared := memStore pre (Vfprintf.stream v+8) (0 : BitVec 128)
  have access : FileAccess cleared (Vfprintf.stream v) := by
    have r : Region cleared (Vfprintf.stream v) 232 := f.ofSpace ((KeptBytes.store pre (Vfprintf.stream v+8) (0 : BitVec 128)).space.trans preSpace)
    exact ⟨r.read,r.write,r.injective⟩
  have reset : WriteRequest.Reset (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v) (field pre (Vfprintf.stream v) 88 64) (field pre (Vfprintf.stream v) 96 64+field pre (Vfprintf.stream v) 88 64) :=
    WriteRequest.resetWindow access _ _
  rw [bufPre,sizePre] at reset
  have writerSpace : Memory.space (Towrite.asWriter pre (Vfprintf.stream v))=Memory.space m := (Towrite.windowFrame ..).space.trans preSpace
  have finalLink := KeptBytes.store (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.coreSlot v) Vfprintf.OutputSite.temporary.pc
  have win (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) : field (Vfprintf.freshMem .temporary v m) (Vfprintf.stream v) off w=field (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v) off w := by
    apply finalLink.load ((f.ofSpace writerSpace).readAt off (w/8) hi nz).1
    intro z hz; obtain rfl := List.mem_singleton.mp hz
    rw [link]
    exact Apart.of_space' writerSpace (fr.apartOut (f.apartOut sep.apart off (w/8) hi nz).symm 392 8 (by decide) (by decide))
  have window := Towrite.windowFrame pre (Vfprintf.stream v)
  have keep (off w : Nat) (hi : off+w/8≤232) (nz : 0<w/8) (gap : off+w/8≤8 ∨ (24≤off ∧ off+w/8≤32) ∨ (48≤off ∧ off+w/8≤56) ∨ 64≤off) :
      field (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v) off w=field pre (Vfprintf.stream v) off w := by
    apply window.load ((f.ofSpace preSpace).readAt off (w/8) hi nz).1
    intro z hz
    simp only [Towrite.windowWrites,List.mem_cons,List.not_mem_nil,or_false] at hz
    have fp := f.ofSpace preSpace
    rcases hz with rfl|rfl|rfl
    · exact fp.apartAt off (w/8) 8 16 hi (by decide) nz (by decide) (by omega)
    · exact fp.apartAt off (w/8) 56 8 hi (by decide) nz (by decide) (by omega)
    · exact fp.apartAt off (w/8) 32 16 hi (by decide) nz (by decide) (by omega)
  have z128 : memLoad (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v+8) 128=0 := by
    unfold Towrite.asWriter
    scan_simp [preSpace,f.skipL,f.hitL]
  have lowE := extractLsb'_memLoad (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v+8) (n:=128) 0 64
    (by decide) (by decide) (by decide)
  have highE := extractLsb'_memLoad (Towrite.asWriter pre (Vfprintf.stream v)) (Vfprintf.stream v+8) (n:=128) 64 64
    (by decide) (by decide) (by decide)
  rw [z128] at lowE highE
  have a8 : Vfprintf.stream v+8+BitVec.ofNat 64 (0/8)=Vfprintf.stream v+BitVec.ofNat 64 8 := by bv_omega
  have a16 : Vfprintf.stream v+8+BitVec.ofNat 64 (64/8)=Vfprintf.stream v+BitVec.ofNat 64 16 := by bv_omega
  rw [a8] at lowE; rw [a16] at highE
  refine ⟨(win 56 64 (by decide) (by decide)).trans reset.base,(win 40 64 (by decide) (by decide)).trans reset.pos,
    (win 32 64 (by decide) (by decide)).trans reset.end_,
    (win 88 64 (by decide) (by decide)).trans ((keep 88 64 (by decide) (by decide) (by decide)).trans bufPre),
    (win 96 64 (by decide) (by decide)).trans ((keep 96 64 (by decide) (by decide) (by decide)).trans sizePre),
    (win 8 64 (by decide) (by decide)).trans (by unfold field; rw [←lowE]; rfl),
    (win 16 64 (by decide) (by decide)).trans (by unfold field; rw [←highE]; rfl),?_,?_⟩
  · unfold Vfprintf.freshMem Vfprintf.linked Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode
      Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
    scan_simp [link,old,err,buffer,fr.skipL,fr.hitL,f.skipL,f.hitL,f.skipA0L,f.hit0L,sep.out,sep.outB0,sep.outA0,
      sep.symm.out,sep.symm.outB0,sep.symm.outA0]
  · unfold Vfprintf.freshMem Vfprintf.linked Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode
      Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared field
    scan_simp [link,old,err,buffer,fr.skipL,fr.hitL,f.skipL,f.hitL,f.skipA0L,f.hit0L,sep.out,sep.outB0,sep.outA0,
      sep.symm.out,sep.symm.outB0,sep.symm.outA0]
    have a := f.apartAt 88 8 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at a
    exact memLoad_memStore_apart_kernel _ _ (f.readAt 88 8 (by decide) (by decide)).1 a


end ProvableZdr.Llama2c.BuildTokenizer.Build
