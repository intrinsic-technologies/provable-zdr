import ProvableZdr.Llama2c.Parts.Checkpoint.TellSites.ToldCells
namespace ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Basic Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
set_option maxRecDepth 14000

private theorem staticCell {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    (e : Entry a 13 37 0x40204c c ds x) {ptr bytes}
    (lo : 0x416fa0 ≤ ptr.toNat) (hi : ptr.toNat+bytes ≤ 0x4180ac) :
    OffsetCell c.rsp (Fread.fp c) ptr bytes := by
  have fr := e.actual.frame
  obtain ⟨_,_,_,heap,_,_,_,_,stdio,_⟩ := fr.files
  obtain ⟨_,own,_,_⟩ := stdio.heapFiles ⟨Fread.fp c,.checkpoint⟩ (by simp)
  have cut : CheckpointSlot l ds0 H0 (atPrefix l ds0) := fr.cut0.extra
  have foreign : FileHeap.Foreign (heapEnv l) ptr bytes :=
    ⟨_,cut.locals.layout.dataSeg,lo,by change ptr.toNat+bytes ≤ _; exact Nat.le_trans hi (by decide)⟩
  have sp := rsp_sub_toNat (a:=readerSp l ds0) (k:=96) (by have := fr.statics.floor; omega)
  change (readerSp l ds0 - 96).toNat = _ at sp
  constructor
  · left; change ptr.toNat+bytes ≤ (c.rsp-32).toNat
    rw [show (c.rsp-32).toNat = _ from e.item.room.window.at_ (k:=32) (by decide),show c.rsp = _ from e.regs.rsp,sp]
    have floor := fr.statics.floor; omega
  · exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
      (show Within (Fread.fp c,Musl.Stdio.fileBytes) (Fread.fp c,allocationBytes) from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes ≤ allocationBytes) _⟩)
      (alloc_foreign heap.inv own foreign).symm

private theorem gsReadable {k : KernelData} (h : Readable k 0x417320 1) : Readable k 0x417324 4 := by
  refine ⟨by decide,?_⟩
  obtain ⟨mp,found,perm⟩ := h.2 0 (by decide)
  intro i hi; refine ⟨mp,?_,perm⟩
  change (Memory.space k).mapping? ((0x417324+i)/4096) = some mp
  change (Memory.space k).mapping? (0x417320/4096) = some mp at found
  rw [show (0x417324+i)/4096 = 0x417320/4096 by omega]; exact found

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first} {c ds x}
    {e : Entry a 13 37 0x40204c c ds x} {now z o rs w args seek}
    {s : AtSeek e now z o rs w args seek} {q y mid log v tell}

theorem AtTell.pin {out replies dest u} (t : AtTell s q y mid log v tell)
    (loc : LocalWord 28 c) (classifier : memLoad c.mem (c.rsp+27) 8 = 0)
    (cfg : CheckpointConfigAt x.machine (readerSp l ds0+104))
    (post : Ftell.Public.Timer.spec.post tell out replies)
    (fr : ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) dest u.machine)
    (ag : Agrees instrs.lifting u)
    (run : Running u l.tid (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []))
    (only : OnlyTask u.machine l.tid) (path : ReaderExtra l ds0 u.machine.external)
    (sent : ReaderSentinels l ds0 u.machine.external) :
    toldEntryAt l dest u (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []) := by
  have mem : out.store = u.machine.external := (running_relation ag run).store
  obtain ⟨view,pipes,cell⟩ := t.cells post
  obtain ⟨stack,regs,ctrl,df⟩ := t.registers post
  have dst : Fread.dst c = c.rsp+36 := loc.2
  have addr36 : (c.rsp+36).toNat = c.rsp.toNat+36 := toNat_add_ofNat e.item.room.window.high (i:=36) (by decide)
  have old := memoryAfter e.actual.frame a.context e.item e.mem e.regs
    (by rw [dst,addr36]; omega) e.memory s.post (KeptBytes.refl o.store [(c.rsp,8)])
  have win := e.item.room.window.of_space (e.item.returnedState s.post).view
  have global := KeptBytes.store o.store (0x417324 : Ptr) (memLoad o.store (word w 4+28) 32)
  have load {p bits} (rd : Readable o.store p (bits/8)) (c' : OffsetCell c.rsp (Fread.fp c) p (bits/8))
      (gap : NumDisjoint (p,bits/8) (0x417324,4)) : memLoad out.store p bits = memLoad o.store p bits := by
    apply (cell p bits rd c').trans
    apply global.load_disj win.injective rd.1
    intro r mem; obtain rfl := List.mem_singleton.mp mem; exact ⟨by decide,gap⟩
  have static {p bits} (rd : Readable o.store p (bits/8)) (lo : 0x416fa0 ≤ p.toNat)
      (hi : p.toNat+bits/8 ≤ 0x4180ac) (gap : NumDisjoint (p,bits/8) (0x417324,4)) :=
    load rd (staticCell e lo hi) gap
  have rd {p n} : Readable o.store p n → Readable out.store p n := Musl.Stdio.Exit.readableOfSpace view
  have shutdown : ExitReads out.store := ⟨⟨rd old.shutdown.fini.1,(static old.shutdown.fini.1 (by decide) (by decide) (by unfold NumDisjoint; decide)).trans old.shutdown.fini.2⟩,
    ⟨rd old.shutdown.weak.1,(static old.shutdown.weak.1 (by decide) (by decide) (by unfold NumDisjoint; decide)).trans old.shutdown.weak.2⟩,
    ⟨rd old.shutdown.lock.1,(static old.shutdown.lock.1 (by decide) (by decide) (by unfold NumDisjoint; decide)).trans old.shutdown.lock.2⟩,
    rd old.shutdown.tid,rd old.shutdown.flag⟩
  have frameLoad (off bits : Nat) (lo : 8 ≤ off) (hi : off+bits/8 ≤ 488) (start : off < 488) :
      memLoad out.store (c.rsp+BitVec.ofNat 64 off) bits = memLoad o.store (c.rsp+BitVec.ofNat 64 off) bits := by
    have addr := toNat_add_ofNat win.high (i:=off) start
    have localRd : Readable o.store (c.rsp+BitVec.ofNat 64 off) (bits/8) := by
      apply win.read.sub <;> rw [win.base,addr] <;> have := win.low <;> omega
    apply load localRd (offsetCellLocal e.item lo hi start)
    right; change (0x417324 : Ptr).toNat+4 ≤ _
    rw [addr]; have below := e.item.below
    have cap : (0x417324 : Ptr).toNat+4 ≤ dataBase+dataLen := by decide
    omega
  have oneCfg : CheckpointConfigAt u.machine (readerSp l ds0+104) := by
    have base : readerSp l ds0+104 = c.rsp+200 := by rw [show c.rsp = _ from e.regs.rsp]; bv_omega
    rw [base] at cfg ⊢
    obtain ⟨rr,fields⟩ := cfg
    refine ⟨mem ▸ Musl.Stdio.Exit.readableOfSpace (view.trans (e.item.returnedState s.post).view) (e.mem ▸ rr),?_⟩
    intro off val member
    have fits : ∀ p ∈ ([(0,4096),(4,11008),(8,32),(12,32),(16,32),(20,32000),(24,4096)] : List (Nat × Nat)), p.1+4 ≤ 28 := by decide
    have fit := fits _ member
    have add : c.rsp+200+BitVec.ofNat 64 off = c.rsp+BitVec.ofNat 64 (200+off) := by rw [BitVec.ofNat_add,←BitVec.add_assoc]; rfl
    rw [←mem,add,frameLoad (200+off) 32 (by omega) (by change 200+off+4 ≤ 488; omega) (by omega),
      readLocalLoad e.item s.post (by change 200+off+4 ≤ 488; omega) (by omega) (.inr (by
        change (Fread.dst c).toNat + (Fread.size c).toNat ≤ (c.rsp+BitVec.ofNat 64 (200+off)).toNat
        rw [dst,loc.1,addr36,toNat_add_ofNat win.high (by omega)]; change _+4 ≤ _; omega)),←add,e.mem]
    exact fields _ _ member
  obtain ⟨_,opened,_,openRes,_,_,htest,move,_⟩ := a.opened
  have fp : Fread.fp c = word p.mid.values 0 :=
    e.reads.space.2.2.trans (move.2.2.2.1.trans ((congrArg (Value.get 64) (htest.get 0 (by decide) (by decide))).trans
      (openRes.same.trans openRes.initialized.1.symm)))
  have tid := (static (bits:=32) old.shutdown.tid (by decide) (by decide) (by unfold NumDisjoint; decide)).trans old.tid
  have spill := frameLoad 16 64 (by decide) (by decide) (by decide)
  have cls := (frameLoad 27 8 (by decide) (by decide) (by decide)).trans
    ((readLocalLoad e.item s.post (off:=27) (bits:=8) (by decide) (by decide) (.inl (by
      change (c.rsp+BitVec.ofNat 64 27).toNat+1 ≤ (Fread.dst c).toNat
      rw [dst,addr36,toNat_add_ofNat win.high (by decide)]; omega))).trans classifier)
  have gs := (cell 0x417324 32 (gsReadable old.shutdown.flag) (staticCell e (by decide) (by decide))).trans
    ((memLoad_memStore_kernel code o.store (0x417324 : Ptr) (by decide) (by decide) _ old.groupWrite).trans
      (e.item.groupAfterTest loc s.post s.one s.keep).2)
  rw [show c.rsp = _ from e.regs.rsp] at spill cls
  obtain ⟨bp,r12,r13,r14,r15,fs,_⟩ := e.shape
  refine ⟨ds0,H0,p,pages,out,rfl,⟨fp ▸ fr,ag,run,only,?_,mem ▸ shutdown,mem ▸ tid⟩,a.context,a.origin,a.close,
    a.owner,a.closeContext,a.apart,t.told loc post,stack.trans e.regs.rsp,?_,mem ▸ pathAt_iff_extra.mpr path,
    ⟨oneCfg,mem ▸ cls,mem ▸ gsReadable shutdown.flag,mem ▸ gs⟩,?_⟩
  · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    have rg := ((running_relation ag run).boundary.at_knows 39 39 (by
      change (39,39) ∈ entryMap (Fn.read_checkpoint.live 16); decide +kernel)).2
    rw [←rg]
    exact ctrl.trans e.control
  · exact ⟨(regs 5 (by decide) (by decide)).trans bp,(regs 12 (by decide) (by decide)).trans r12,
      (regs 13 (by decide) (by decide)).trans r13,(regs 14 (by decide) (by decide)).trans r14,
      (regs 15 (by decide) (by decide)).trans r15,(regs 53 (by decide) (by decide)).trans fs,df,
      spill.trans old.spill,mem ▸ sentinels_iff.mpr sent⟩
  · have eqn : u.machine.external.pipes = x.machine.external.pipes := by rw [←mem,←e.mem]; exact pipes.trans (headerPipes s.post)
    exact Eq.trans (by unfold Spec.Llama2c.pipeBytes KernelData.pipe?; rw [eqn]) e.source
end
end ProvableZdr.Llama2c.Parts.Checkpoint.TellSites
