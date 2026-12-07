import ProvableZdr.Llama2c.ReadCheckpoint.OpenedFile
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderGeometry
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderDirection

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

/-- The actual call made at block 2, after the successful fopen return. -/
abbrev firstCall (w args : Regs) (m : KernelData) : Call := ⟨args,memStore m (slot w) (0x401faf : Ptr)⟩

/-- In addition to the fread entry layout, the first read has a null buffer
window. Its first four bytes must come from the checkpoint inode. -/
structure FirstHeader (c : Call) (above : Nat) : Prop where
  room : HeaderRoom c above
  one : word c.args 2=1
  size : Fread.size c=4
  df : c.args[22].get 1=0
  timer : NoArmedTimer c.mem
  ret : c.Returnable
  pc : c.ret=0x401faf
  first : Fread.first c=0
  last : Fread.last c=0

theorem FirstHeader.noPrefix {c above} (h : FirstHeader c above) : (Fread.takeCount c).toNat=0 := by
  rw [Fread.takeCount,Fread.clipped_length,h.first,h.last,BitVec.sub_self]; rfl

/-- A return state for the first header item. It retains the exact fopen
prefix, fread suffix and public post at the observed return address. -/
def FirstReadResult (before : State) : State := fun v' m' rs =>
  ∃ v m prior w args suffix, before v m prior ∧ word v 0 ≠ 0 ∧ RegistersKeptBut [19] v w ∧
    Fread1Args w args ∧ rs=prior++suffix ∧
    Fread.regularSpec.post (firstCall w args m) ⟨v',some ⟨64,0x401faf⟩,m'⟩ suffix

theorem FirstHeader.calls {S : Callees} (plan : Plan S) {before : State} {v m prior w args above}
    (h : FirstHeader (firstCall w args m) above) (cap : 4 ≤ plan.limit)
    (old : before v m prior) (nz : word v 0≠0) (test : RegistersKeptBut [19] v w)
    (move : Fread1Args w args)
    (refill : ∀ n k log, Fread.History (firstCall w args m) n k log → n.toNat < 4 →
      Fread.RefillRoom (firstCall w args m) n k) :
    Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf (FirstReadResult before) prior := by
  let d := firstCall w args m
  have bytes : (Fread.size d).toNat=4 := by rw [show Fread.size d=4 from h.size]; rfl
  have rr : Fread.RegularReady d :=
    ⟨h.room.entry h.one (h.size ▸ (by decide)),h.ret,h.room.layout,h.df,h.timer,
      fun n k log past lt => refill n k log past (bytes ▸ lt)⟩
  refine ⟨d,show (Fread.size d).toNat ≤ plan.limit from bytes ▸ cap,⟨⟨rfl,rfl⟩,rr⟩,?_,fun _ _ _ impossible => impossible.elim,
    fun _ _ _ _ impossible => impossible.elim, Or.inl rfl⟩
  intro out suffix post
  have tag := post.1.1.trans (congrArg (fun pc => some (⟨64,pc⟩ : Value)) h.pc)
  obtain ⟨v',tag',m'⟩ := out
  dsimp at tag
  subst tag'
  exact ⟨rfl,v,m,prior,w,args,suffix,old,nz,test,move,rfl,post⟩

theorem OpenedStream.stackAfterTest {c initial entryTid body s E H tp above phase tid v m rs w}
    (opened : OpenedStream (openContext c initial entryTid body s E H tp above phase) tid v m rs)
    (test : RegistersKeptBut [19] v w) : word w 4=c.rsp-88 ∧ slot w=c.rsp-96 := by
  have rspV : word v 4=(atFopen c).rsp+8 := opened.1.1.2.1
  have rspW : word w 4=c.rsp-88 := by
    rw [show word w 4=word v 4 from congrArg (Value.get 64) (test.get 4 (by decide) (by decide))]
    rw [rspV,atFopenRsp]; bv_omega
  exact ⟨rspW,by unfold slot; rw [rspW]; bv_omega⟩

theorem AtEntry.firstHeader {c initial entryTid body s E H tp above phase tid v m rs w}
    (entry : AtEntry c initial entryTid body s E H tp above phase tid)
    (full : Window c.mem c.rsp 2304 above)
    (foreign : FileHeap.Foreign E (c.rsp-BitVec.ofNat 64 2304) (2304+above))
    (opened : OpenedStream (openContext c initial entryTid body s E H tp (above+96) phase) tid v m rs)
    (nz : word v 0≠0) (test : RegistersKeptBut [19] v w) :
    Writable code m (slot w) 8 ∧ ∀ args, Fread1Args w args → FirstHeader (firstCall w args m) (above+96) := by
  let p := word v 0
  have win := entry.openedWindow opened nz full foreign
  have at_ := (opened.success nz)
  obtain ⟨df,H',inv,f,owned⟩ := at_
  have alloc := opened.allocation nz
  obtain ⟨rspW,slotEq⟩ := opened.stackAfterTest test
  have wr : Writable code m (slot w) 8 := slotEq ▸ win.writeAt (k:=96) (by decide) (by decide)
  refine ⟨wr,?_⟩
  intro args move
  let d := firstCall w args m
  have rspD : d.rsp=c.rsp-96 := move.2.2.2.2.2.1.trans slotEq
  have file : Fread.fp d=p := move.2.2.2.1.trans (congrArg (Value.get 64) (test.get 0 (by decide) (by decide)))
  have sz : Fread.size d=4 := move.2.1
  have dest : Fread.dst d=c.rsp-68 := by
    change word args 7=_; rw [move.1,rspW]; bv_omega
  have frame : KeptBytes m d.mem [(slot w,8)] := KeptBytes.store _ _ _
  have big := win.of_space frame.space
  have window : Window d.mem d.rsp 2208 (above+96) := by
    rw [rspD]; exact big.lower (by decide : 96≤2304)
  have ranges : windowRange d.rsp 2208 (above+96)=windowRange c.rsp 2304 above := by
    unfold windowRange; rw [rspD,BitVec.sub_sub]; exact Prod.ext rfl (by omega)
  have gap : NumDisjoint (p,allocationBytes) (windowRange c.rsp 2304 above) := alloc.apart _ foreign
  have each (off bits : Nat) (fit : off+bits/8 ≤ Musl.Stdio.fileBytes) :
      field d.mem p off bits=field m p off bits := by
    have addr : (p+BitVec.ofNat 64 off).toNat = p.toNat+off := toNat_add_ofNat alloc.read.1 (show off<allocationBytes by change off+bits/8≤232 at fit; change off<1264; omega)
    have lim := alloc.read.1
    apply frame.load_disj win.injective (by rw [addr]; change p.toNat+1264≤_ at lim; change off+bits/8≤232 at fit; omega)
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨wr.1,NumDisjoint.within (show Within (p+BitVec.ofNat 64 off,bits/8) (p,allocationBytes) from ?_)
      (HeapHere.within win (show InWindow c.rsp 2304 above (slot w,8) from ⟨96,by decide,by dsimp; omega,slotEq⟩)) gap⟩
    unfold Within; dsimp only; rw [addr]; change off+bits/8≤232 at fit; change _ ∧ _≤p.toNat+1264; omega
  have rep := f.rep.ofFields frame.space each
  have destn : (Fread.dst d).toNat=c.rsp.toNat-68 := dest ▸ win.at_ (k:=68) (by decide)
  have spn : d.rsp.toNat=c.rsp.toNat-96 := rspD ▸ win.at_ (k:=96) (by decide)
  have low := full.low
  have rm : HeaderRoom d (above+96) := by
    refine ⟨window,by omega,file ▸ rep,file ▸ frame.readable alloc.read,?_,?_,?_,?_⟩
    · rw [file,ranges]; exact gap
    · rw [destn,spn]; omega
    · rw [destn,spn,sz]; change c.rsp.toNat-68+4≤c.rsp.toNat-96+(above+96); omega
    · rw [dest,sz]; exact big.writeAt (k:=68) (by decide) (by decide)
  have pc : d.ret=0x401faf := by
    change memLoad (memStore m (slot w) _) d.rsp 64=_
    rw [show d.rsp=slot w from move.2.2.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  refine ⟨rm,move.2.2.1,sz,?_,?_,⟨?_,pc ▸ (by decide)⟩,pc,?_,?_⟩
  · change args[22].get 1=0
    rw [move.df,test.get 22 (by decide) (by decide)]; exact df
  · have nt : NoArmedTimer m := entry.openedTimer opened nz
    obtain ⟨b,eq⟩ := frame.eq
    rw [eq]; exact nt
  · rw [rspD]; exact big.readAt (k:=96) (by decide) (by omega)
  · change field d.mem (Fread.fp d) 8 64=0; rw [file,each 8 64 (by decide)]; exact f.rpos
  · change field d.mem (Fread.fp d) 16 64=0; rw [file,each 16 64 (by decide)]; exact f.rend

end ProvableZdr.Llama2c.ReadCheckpoint
