import ProvableZdr.Llama2c.Musl.Fmt.Print.StringDryCopy

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

attribute [local irreducible] X86Proofs.memStore X86Proofs.memLoad
set_option maxRecDepth 8192

private abbrev freshWrites (v : Call) := [(Vfprintf.stream v,4),(Vfprintf.errSlot v,4),
  (Vfprintf.stream v+96,8),(Vfprintf.stream v+56,8),(Vfprintf.oldBuffer v,8),(Vfprintf.stream v+88,8),
  (Vfprintf.stream v+32,16),(Vfprintf.coreSlot v,8)]++Towrite.writes (Vfprintf.stream v)++
  [(Vfprintf.coreSlot v,8)]

private theorem freshFoot (v : Call) (m : KernelData) :
    KeptBytes m (Vfprintf.freshMem .temporary v m) (freshWrites v) := by
  have clear := (KeptBytes.store m (Vfprintf.stream v) (memLoad m (Vfprintf.stream v) 32 &&& 0xffffffdf)).trans
    (KeptBytes.store (Vfprintf.cleared v m) (Vfprintf.errSlot v) (Vfprintf.oldError v m))
  exact (((clear.trans (Vfprintf.temporaryFrame v _)).trans (KeptBytes.store _ _ _)).trans
    (Towrite.frame _ _)).trans (KeptBytes.store _ _ _)

structure SnFresh (vf : Call) (B D : BitVec 64) (L : Nat) (dry m : KernelData) : Prop where
  kept : KeptBytes dry m [(B,1080)]
  file : SnFile B D L 0 0 m
  flags : memLoad m (stringFile B) 32=0
  gp : memLoad m (B+440#64) 32=16
  base : memLoad m (B+456#64) 64=B+1136#64
  footer : Vfprintf.Footer vf m
  old : memLoad m (B+424#64) 64=B+830#64
  pc : memLoad m (B+392#64) 64=Vfprintf.OutputSite.temporary.pc

set_option maxHeartbeats 1000000 in
theorem snFreshFile {vf B D L dry} (h : StringMode vf B dry) (copy : SnDryCopy vf B dry)
    (initial : StringFileReady vf.mem B D) (lower : KeptBytes vf.mem dry [(B,808)])
    (out : Region dry D (L+1)) (apart : Apart dry D (L+1) B 1328) (bound : L<2147483647) :
    SnFresh vf B D L dry (Vfprintf.freshMem .temporary vf dry) := by
  let m := Vfprintf.freshMem .temporary vf dry
  have fr := h.frame
  have low := fr.low
  have original := fr.ofSpace lower.space.symm
  have high := aboveStores original lower (by decide : 0<808)
  have flags := h.flags
  have stack : Vfprintf.base vf=B+400#64 := by unfold Vfprintf.base; rw [h.sp]; bv_omega
  have link : Vfprintf.coreSlot vf=B+392#64 := by unfold Vfprintf.coreSlot; rw [stack]; bv_omega
  have old : Vfprintf.oldBuffer vf=B+424#64 := by unfold Vfprintf.oldBuffer; rw [stack]; bv_omega
  have err : Vfprintf.errSlot vf=B+412#64 := by unfold Vfprintf.errSlot; rw [stack]; bv_omega
  have buffer : Vfprintf.scratchBuffer vf=snBuffer B := by unfold Vfprintf.scratchBuffer snBuffer; rw [stack]; bv_omega
  have foot := freshFoot vf dry
  have range {w : Range} (hw : w∈freshWrites vf) : B.toNat≤w.1.toNat ∧ w.1.toNat+w.2≤B.toNat+1080 ∧
      (w.1.toNat+w.2≤B.toNat+432 ∨ B.toNat+848≤w.1.toNat) := by
    simp only [freshWrites,Towrite.writes,Towrite.windowWrites,Towrite.markedWrites,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [h.stream,link,err,old] <;> sn_arith low
  have kept : KeptBytes dry m [(B,1080)] := by
    apply (KeptBytes.refl ..).absorb foot
    intro w hw; have r := range hw
    exact ⟨(B,1080),by simp,r.1,r.2.1,by dsimp only; omega⟩
  have stable {x : BitVec 64} {r : Nat} (lo : B.toNat+432≤x.toNat) (hi : x.toNat+r/8≤B.toNat+848) :
      memLoad m x r=memLoad dry x r := by
    apply foot.load (by omega); intro w hw; have g := range hw; apply fr.apartNat <;> omega
  have footer := copy.footer.kept foot (by
    intro i hi w hw; have g := range hw; have addr := vfFooterAddr h.sp low i
    apply fr.apartNat <;> omega)
  let pre := Towrite.markMode (Vfprintf.modeLink .temporary vf (Vfprintf.flagsSaved vf dry)) (Vfprintf.stream vf)
  have V : Memory.space pre=Memory.space dry := by
    simp only [pre,Towrite.markMode,Vfprintf.modeLink,Vfprintf.modeBefore,Vfprintf.temporary,Vfprintf.flagsSaved,
      Vfprintf.cleared,space_memStore]
  have buf : field pre (Vfprintf.stream vf) 88 64=snBuffer B := by
    unfold pre Towrite.markMode Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared field
    scan_simp [h.stream,stringFile,old,link,err,buffer,fr.skipL,fr.hitL]
  have size : field pre (Vfprintf.stream vf) 96 64=80#64 := by
    unfold pre Towrite.markMode Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared field
    scan_simp [h.stream,stringFile,old,link,err,buffer,fr.skipL,fr.hitL]
  let cleared := memStore pre (Vfprintf.stream vf+8) (0 : BitVec 128)
  have access : FileAccess cleared (Vfprintf.stream vf) := by
    rw [h.stream]
    have f : Region cleared (stringFile B) 232 := (fr.sub 848 232 (by decide) (by decide)).ofSpace ((KeptBytes.store pre (Vfprintf.stream vf+8) (0 : BitVec 128)).space.trans V)
    exact ⟨f.read,f.write,f.injective⟩
  have reset : WriteRequest.Reset (Towrite.asWriter pre (Vfprintf.stream vf)) (Vfprintf.stream vf)
      (field pre (Vfprintf.stream vf) 88 64) (field pre (Vfprintf.stream vf) 96 64+field pre (Vfprintf.stream vf) 88 64) :=
    WriteRequest.resetWindow access _ _
  rw [buf,size,BitVec.add_comm 80#64,h.stream] at reset
  have view : Memory.space (Towrite.asWriter pre (Vfprintf.stream vf))=Memory.space dry :=
    (Towrite.windowFrame ..).space.trans V
  have finalLink := KeptBytes.store (Towrite.asWriter pre (Vfprintf.stream vf)) (Vfprintf.coreSlot vf) Vfprintf.OutputSite.temporary.pc
  have win (off : Nat) (hi : off+8≤232) :
      field m (stringFile B) off 64=field (Towrite.asWriter pre (Vfprintf.stream vf)) (stringFile B) off 64 := by
    have offN : (stringFile B+BitVec.ofNat 64 off).toNat=B.toNat+848+off := by
      rw [stringFile,BitVec.add_assoc,←BitVec.ofNat_add,offLit low (848+off) (by omega)]; omega
    apply finalLink.load (by omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have addr := offLit low 392 (by decide)
    apply Apart.of_space' view; rw [link]; apply fr.apartNat <;> (try dsimp only); all_goals omega
  rw [h.stream] at win
  have prior (off width : Nat) (fit : off+width/8≤232 ∧ 0<width/8) :
      field dry (stringFile B) off width=field vf.mem (stringFile B) off width := by
    have where_ : stringFile B+BitVec.ofNat 64 off=B+BitVec.ofNat 64 (848+off) := by rw [stringFile,BitVec.add_assoc,BitVec.ofNat_add]
    unfold field; rw [where_]
    exact high (BitVec.ofNat 64 (848+off)) width (by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega)
  have beforeB := (prior 88 64 (by decide)).trans initial.print.bufAddr
  have beforeW := (prior 72 64 (by decide)).trans initial.print.writeCallback
  have beforeL := (prior 144 32 (by decide)).trans initial.print.lbf
  have beforeC := (prior 152 64 (by decide)).trans initial.print.cookieAddr
  have cur := (high 832 64 (by decide)).trans initial.print.dest
  have rm0 : memLoad vf.mem (B+840#64) 64=2147483646#64 := by
    simpa only [stringCookie,Scan.add_add_lit,BitVec.reduceAdd,BitVec.ofNat_eq_ofNat] using initial.print.available
  have rm := (high 840 64 (by decide)).trans rm0
  simp only [field,stringFile,stringCookie,BitVec.ofNat_eq_ofNat,Scan.add_add_lit,BitVec.reduceAdd] at beforeB beforeW beforeL beforeC cur rm flags
  have f0 : memLoad m (stringFile B) 32=0 := by
    unfold m Vfprintf.freshMem Vfprintf.linked Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode
      Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
    scan_simp [h.stream,stringFile,old,link,err,fr.skipL,fr.hitL,flags]
  refine ⟨kept,⟨fr.ofSpace foot.space,out.ofSpace foot.space,Apart.of_space' foot.space apart,by omega,by decide,bound,
    (win 32 (by decide)).trans reset.end_,?_,(win 56 (by decide)).trans reset.base,?_,?_,?_,?_,
    by rw [f0]; rfl,?_,?_⟩,f0,(stable (by sn_arith low) (by sn_arith low)).trans copy.gp,
    (stable (by sn_arith low) (by sn_arith low)).trans copy.base,footer,?_,?_⟩
  · simpa [u64] using (win 40 (by decide)).trans reset.pos
  all_goals unfold Vfprintf.freshMem Vfprintf.linked Vfprintf.enabled Vfprintf.modeResult Towrite.win Towrite.asWriter Towrite.markMode Vfprintf.modeLink Vfprintf.modeBefore Vfprintf.temporary Vfprintf.flagsSaved Vfprintf.cleared
  all_goals scan_simp [field,h.stream,stringFile,stringCookie,snBuffer,link,old,err,buffer,snWritePC,fr.skipL,fr.hitL,
    beforeW,beforeB,beforeL,beforeC,cur,rm,u64]

end ProvableZdr.Llama2c.Musl.Fmt.Print
