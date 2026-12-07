import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatRoom
import ProvableZdr.Llama2c.Musl.Fmt.Print.StderrTempReady

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Calls Mallocng Musl.Fmt Musl.Fmt.Scan Musl.Stdio.Vfprintf

set_option maxRecDepth 8192
attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad

/-- Installing the temporary stderr buffer changes the FILE fields and
    three words in the vfprintf frame. -/
theorem checkpointTempRanges {c : Call} {z} (hz : z∈[(stream c,4)]++installWrites c) :
    (∃ k : Nat, k∈[396,384,416] ∧ z.1=c.rsp-BitVec.ofNat 64 k ∧ z.2≤8) ∨
    (∃ k : Nat, z.1=stream c+BitVec.ofNat 64 k ∧ k+z.2≤232 ∧ 0<z.2) := by
  simp only [installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inr ⟨0,by simp,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inl ⟨396,by decide,by unfold errSlot base; bv_omega,by dsimp only; decide⟩
  · exact .inr ⟨96,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inr ⟨56,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inl ⟨384,by decide,by unfold oldBuffer base; bv_omega,by dsimp only; decide⟩
  · exact .inr ⟨88,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inr ⟨32,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inl ⟨416,by decide,by unfold coreSlot base; bv_omega,by dsimp only; decide⟩
  · exact .inr ⟨136,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inr ⟨8,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inr ⟨56,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inr ⟨32,rfl,by dsimp only; decide,by dsimp only; decide⟩
  · exact .inl ⟨416,by decide,by unfold coreSlot base; bv_omega,by dsimp only; decide⟩

/-- The dry formatter and the installation of the 80-byte stderr buffer
    preserve every rodata byte consumed by the emitting formatter. -/
theorem checkpointEmitImage {vf d : Call} {o above} (w : Window vf.mem vf.rsp 1984 (above+224))
    (floor : 0x419000≤vf.rsp.toNat-1984) (fp : stream vf=stderr) (image : Mallocng.RodataAtLaunch vf.mem)
    (child : CoreChild vf d 0) (mem : d.mem=dryMem vf) (post : Musl.Fmt.Print.DryResult d (Musl.Fmt.Print.coreBase d) o) :
    Mallocng.RodataAtLaunch (freshMem .temporary vf o.store) := by
  have dry := (checkpointDryFrame w child mem post).1
  have low := w.low; have top := w.high
  have start : (vf.rsp-808).toNat=vf.rsp.toNat-808 := w.at_ (k:=808) (by decide)
  have checked := Parts.Checkpoint.ExitB24.imageAfterWrites image dry (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    change 0x415de8≤(vf.rsp-808).toNat ∧ (vf.rsp-808).toNat+808≤Memory.userLimit; omega)
  apply Parts.Checkpoint.ExitB24.imageAfterWrites checked ((KeptBytes.store o.store (stream vf) (memLoad o.store (stream vf) 32 &&& 0xffffffdf)).trans (installFrame vf o.store))
  intro r hr
  rcases checkpointTempRanges hr with ⟨k,member,addr,size⟩|⟨k,addr,size,nz⟩
  · have small : k≤416 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl|rfl <;> decide
    have large : 8≤k := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with rfl|rfl|rfl <;> decide
    rw [addr,w.at_ (by omega)]; omega
  · rw [addr,fp,toNat_add_ofNat (n:=232) (by decide) (by omega : k<232)]
    have limits : 0x415de8≤stderr.toNat ∧ stderr.toNat+232≤Memory.userLimit := by decide
    omega

/-- A word in or above the va_list copy survives the temporary buffer
    installation. The three stack scratch words end below the copy. -/
private theorem aboveTemp {c : Call} {m up p n} (w : Window m c.rsp 1984 (up+224))
    (floor : 0x419000≤c.rsp.toNat-1984) (fp : stream c=stderr)
    (above : c.rsp.toNat-368≤p.toNat) (cap : p.toNat+n/8≤Memory.userLimit) :
    memLoad (freshMem .temporary c m) p n=memLoad m p n := by
  let fr := (KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)).trans (installFrame c m)
  apply fr.load cap
  intro z hz
  rcases checkpointTempRanges hz with ⟨k,member,addr,size⟩|⟨off,addr,small,nz⟩
  · have limits : 384≤k ∧ k≤416 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl <;> decide
    rw [addr]; apply w.injective.apart cap _ (.inr _)
    all_goals try dsimp only
    all_goals rw [w.at_ (by omega)]; have := w.low; have := w.high; omega
  · rw [addr,fp]
    have smallOff : off<232 := by omega
    have limit : stderr.toNat+232≤0x419000 := by decide
    have nat := toNat_add_ofNat (a:=stderr) (n:=232) (by decide) smallOff
    apply w.injective.apart cap _ (.inr _)
    all_goals try dsimp only
    all_goals rw [nat]; have := w.high; omega

/-- At the output call the copied SysV GP cursor and save-area pointer are
    those supplied by fprintf, after both dry formatting and FILE setup. -/
theorem checkpointEmitCopy {c d actual : Call} {up o} (w : Window c.mem c.rsp 1984 (up+224))
    (floor : 0x419000≤c.rsp.toNat-1984) (fp : stream c=stderr) (room : DryRoom c)
    (core : CoreChild c d 0) (mem : d.mem=dryMem c) (result : Musl.Fmt.Print.DryResult d (Musl.Fmt.Print.coreBase d) o)
    (actualMem : actual.mem=freshMem .temporary c o.store) :
    memLoad actual.mem (copy c) 32=memLoad c.mem (Vfprintf.source c) 32 ∧
      memLoad actual.mem (copy c+16) 64=memLoad c.mem (Vfprintf.source c+16) 64 ∧
      Memory.space actual.mem=Memory.space c.mem ∧
      ∀ (p : Ptr) (n : Nat), c.rsp.toNat≤p.toNat → p.toNat+n/8≤Memory.userLimit →
        memLoad actual.mem p n=memLoad c.mem p n := by
  have copyAt : copy c=c.rsp-368 := by unfold copy base; bv_omega
  have last : base c+56=c.rsp-352 := by unfold base; bv_omega
  have tail : copy c+16=base c+56 := by unfold copy; bv_omega
  have link : coreSlot c=c.rsp-416 := by unfold coreSlot base; bv_omega
  have sig := dryCopy room (by rw [copyAt,last]; exact w.apartAt (k:=368) (k':=352) (by decide) (by decide) (by omega) (by omega) (.inl (by decide)))
    (by rw [copyAt,link]; exact w.apartAt (k:=368) (k':=416) (by decide) (by decide) (by omega) (by omega) (.inr (by decide)))
    (by rw [last,link]; exact w.apartAt (k:=352) (k':=416) (by decide) (by decide) (by omega) (by omega) (.inr (by decide)))
  have src := extractLsb'_memLoad c.mem (Vfprintf.source c) (n:=128) 0 32 (by decide) (by decide) (by decide)
  have dst := extractLsb'_memLoad (dryMem c) (copy c) (n:=128) 0 32 (by decide) (by decide) (by decide)
  rw [sig.1] at dst
  have gp : memLoad (dryMem c) (copy c) 32=memLoad c.mem (Vfprintf.source c) 32 := by simpa using dst.symm.trans src
  have scratch := result.2.2.2
  have start : Musl.Fmt.Print.coreBase d=c.rsp-744 := by unfold Musl.Fmt.Print.coreBase; rw [core.sp,link]; bv_omega
  have init := checkpointDryFrame w core mem result
  have vw := w.of_space init.1.space
  have cv := w.of_space ((congrArg Memory.space mem).trans (dryFrame c).space)
  have keep (p : Ptr) (n : Nat) (lo : c.rsp.toNat-368≤p.toNat) (hi : p.toNat+n/8≤Memory.userLimit) :
      memLoad actual.mem p n=memLoad (dryMem c) p n := by
    rw [actualMem,aboveTemp vw floor fp lo hi,←mem]
    apply scratch.load hi
    intro z hz; obtain rfl := List.mem_singleton.mp hz
    rw [start]
    apply cv.injective.apart hi _ (.inr _)
    all_goals try dsimp only
    all_goals rw [show (c.rsp-744).toNat=c.rsp.toNat-744 from w.at_ (k:=744) (by decide)]; have := w.low; have := w.high; omega
  have sc : (copy c).toNat=c.rsp.toNat-368 := copyAt ▸ w.at_ (k:=368) (by decide)
  have sl : (base c+56).toNat=c.rsp.toNat-352 := last ▸ w.at_ (k:=352) (by decide)
  obtain ⟨_,fresh⟩ := freshFrame .temporary c o.store
  refine ⟨(keep _ _ (by rw [sc]; exact Nat.le_refl _) (copyAt ▸ (w.readAt (k:=368) (n:=4) (by decide) (by omega)).1)).trans gp,?_,
    (congrArg Memory.space actualMem).trans (fresh.space.trans init.1.space),?_⟩
  · rw [tail]
    exact (keep _ _ (by rw [sl]; omega) (last ▸ (w.readAt (k:=352) (n:=8) (by decide) (by omega)).1)).trans sig.2
  · intro p n above cap
    rw [actualMem,aboveTemp vw floor fp (by omega) cap]
    apply init.1.load cap
    intro z hz; obtain rfl := List.mem_singleton.mp hz
    apply w.injective.apart cap _ (.inr _)
    all_goals try dsimp only
    all_goals rw [show (c.rsp-808).toNat=c.rsp.toNat-808 from w.at_ (k:=808) (by decide)]; have := w.low; have := w.high; omega

private def preservedFields : List (Nat × Nat) := [(72,64),(120,32),(144,32)]

private theorem failedFreshField {vf : Call} {m up off bits}
    (w : Window m vf.rsp 1984 (up+224)) (floor : 0x419000≤vf.rsp.toNat-1984)
    (fp : stream vf=stderr) (file : FileAccess m (stream vf))
    (which : (off,bits)∈preservedFields) :
    field (freshMem .temporary vf m) (stream vf) off bits=field m (stream vf) off bits := by
  have fits : ∀ r∈preservedFields, r.1+r.2/8≤232 ∧ 0<r.2/8 := by decide
  obtain ⟨fit,nz⟩ := fits _ which
  have sep : ∀ r∈preservedFields, ∀ x∈([(0,4),(96,8),(56,8),(88,8),(32,16),(136,4),(8,16)] : List (Nat × Nat)),
      x.1+x.2≤232 ∧ 0<x.2 ∧ (r.1+r.2/8≤x.1 ∨ x.1+x.2≤r.1) := by decide
  have same (a n : Nat) (ha : (a,n)∈[(0,4),(96,8),(56,8),(88,8),(32,16),(136,4),(8,16)]) :=
    file.apartAt off (bits/8) a n fit (sep _ which _ ha).1 nz (sep _ which _ ha).2.1 (sep _ which _ ha).2.2
  have stk (k n : Nat) (hk : n≤k ∧ k≤1984) :
      Apart m (stream vf+BitVec.ofNat 64 off) (bits/8) (vf.rsp-BitVec.ofNat 64 k) n := by
    rw [fp]; exact (checkpointStackApartStderr w floor k n off (bits/8) ⟨hk.1,hk.2,fit,nz⟩).symm
  have err : errSlot vf=vf.rsp-396 := by unfold errSlot base; bv_omega
  have old : oldBuffer vf=vf.rsp-384 := by unfold oldBuffer base; bv_omega
  have link : coreSlot vf=vf.rsp-416 := by unfold coreSlot base; bv_omega
  have fr := (KeptBytes.store m (stream vf) (memLoad m (stream vf) 32 &&& 0xffffffdf)).trans (installFrame vf m)
  apply fr.load (file.readAt off (bits/8) fit nz).1
  intro z hz
  simp only [installWrites,tempTailWrites,Towrite.writes,Towrite.markedWrites,Towrite.windowWrites,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using same 0 4 (by decide)
  · exact err ▸ stk 396 4 (by decide)
  · exact same 96 8 (by decide)
  · exact same 56 8 (by decide)
  · exact old ▸ stk 384 8 (by decide)
  · exact same 88 8 (by decide)
  · exact same 32 16 (by decide)
  · exact link ▸ stk 416 8 (by decide)
  · exact same 136 4 (by decide)
  · exact same 8 16 (by decide)
  · exact same 56 8 (by decide)
  · exact same 32 16 (by decide)
  · exact link ▸ stk 416 8 (by decide)

/-- The emitting core sees the linked stderr line-buffer setting through
    the temporary FILE installation, including on its final newline. -/
theorem checkpointFreshStderrLbf {vf : Call} {m up} (w : Window m vf.rsp 1984 (up+224))
    (floor : 0x419000≤vf.rsp.toNat-1984) (fp : stream vf=stderr)
    (rep : FileRep m (stream vf) .stderr) (file : FileAccess m (stream vf)) :
    field (freshMem .temporary vf m) (stream vf) 144 32=0xffffffff :=
  (failedFreshField w floor fp file (off:=144) (bits:=32) (by decide)).trans (rep.stderrLbf rfl)

/-- The return link, stack scratch, FILE callback and descriptor at the
    emitting printf_core are facts about the same reached memory. -/
theorem checkpointRenderFrame {vf actual : Call} {m up} (w : Window m vf.rsp 1984 (up+224))
    (floor : 0x419000≤vf.rsp.toNat-1984) (fp : stream vf=stderr) (rep : FileRep m (stream vf) .stderr)
    (room : FreshRoom .temporary vf m) (core : CoreChild vf actual (stream vf))
    (mem : actual.mem=freshMem .temporary vf m) :
    actual.Returnable ∧ Musl.Fmt.Region actual.mem (Musl.Fmt.Print.coreBase actual) 336 ∧
      field actual.mem (stream vf) 72 64=link "__stdio_write" ∧ field actual.mem (stream vf) 120 32=2 ∧
      Readable actual.mem (scratchBuffer vf) 80 ∧ Writable code actual.mem (scratchBuffer vf) 80 ∧
      Apart actual.mem (coreSlot vf) 8 (scratchBuffer vf) 80 := by
  have start : coreSlot vf=vf.rsp-416 := by unfold coreSlot base; bv_omega
  have buf : scratchBuffer vf=vf.rsp-296 := by unfold scratchBuffer base; bv_omega
  have scratch : Musl.Fmt.Print.coreBase actual=vf.rsp-744 := by unfold Musl.Fmt.Print.coreBase; rw [core.sp,start]; bv_omega
  let fr := (KeptBytes.store m (stream vf) (memLoad m (stream vf) 32 &&& 0xffffffdf)).trans (installFrame vf m)
  have view := w.of_space ((congrArg Memory.space mem).trans fr.space)
  have ret : actual.ret=OutputSite.temporary.pc := by
    unfold Call.ret; rw [core.sp,mem]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ room.link
  have file := room.file
  have stable {off bits} (h : (off,bits)∈preservedFields) :
      field actual.mem (stream vf) off bits=field m (stream vf) off bits :=
    mem ▸ failedFreshField w floor fp file h
  have region : Musl.Fmt.Region actual.mem (Musl.Fmt.Print.coreBase actual) 336 :=
    ⟨scratch ▸ view.readAt (k:=744) (by decide) (by omega),scratch ▸ view.writeAt (k:=744) (by decide) (by decide),
      fun a b _ _ ne same => view.injective a b trivial trivial ne same⟩
  refine ⟨⟨core.sp ▸ start ▸ view.readAt (k:=416) (by decide) (by omega),ret ▸ (by decide)⟩,region,
    (stable (off:=72) (bits:=64) (by decide)).trans rep.callbacks.2.2.2,
    (stable (off:=120) (bits:=32) (by decide)).trans rep.descriptor,
    buf ▸ view.readAt (k:=296) (by decide) (by omega),buf ▸ view.writeAt (k:=296) (by decide) (by decide),?_⟩
  rw [start,buf]; exact view.apartAt (k:=416) (k':=296) (by decide) (by decide) (by omega) (by omega) (.inl (by decide))

/-- The stderr FILE right after vfprintf enables its 80-byte temporary buffer:
    an empty write window on that buffer, an empty read window, the cleared
    error flag, and the saved original buffer pointer. -/
theorem checkpointFreshFile {v : Call} {B : Ptr} {m : KernelData} (sep : Sep m B 808 (Vfprintf.stream v) 232)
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
    simp only [BitVec.add_zero] at a
    exact memLoad_memStore_apart_kernel _ _ (f.readAt 88 8 (by decide) (by decide)).1 a



end ProvableZdr.Llama2c.ReadCheckpoint
