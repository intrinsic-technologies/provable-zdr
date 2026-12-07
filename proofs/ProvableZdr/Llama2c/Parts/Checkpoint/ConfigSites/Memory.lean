import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Fread
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderFrame

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

structure MemoryAt (l : Launch) (ds0 : List Decision) (k : KernelData) : Prop where
  spill : memLoad k ((readerSp l ds0 - 96)+16) 64 = readerSp l ds0 + 136
  sent : sentinels (readerSp l ds0) k
  path : pathAt l ds0 k
  groupWrite : Writable code k 0x417324 4
  shutdown : ExitReads k
  tid : memLoad k 0x4180a8 32 = BitVec.ofNat 32 l.tid.val

theorem memoryAfter {l : Launch} {ds0 H0 ds s c pages pos o rs k} {p : FileMalloc l}
    (frame : ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) ds s)
    (ctx : ReaderFopenContext l ds0 H0 p.a)
    (item : TimerItem c 488 l.initial l.ports.model pages l.body pos)
    (mem : c.mem = s.external) (regs : ReaderCallEntry l ds0 c.args)
    (aboveSpill : c.rsp.toNat+24 ≤ (Fread.dst c).toNat)
    (before : MemoryAt l ds0 c.mem) (post : Fread.Timer.regularSpec.post c o rs)
    (push : KeptBytes o.store k [(c.rsp,8)]) : MemoryAt l ds0 k := by
  let path := reg (atPrefix l ds0) .rdi
  let sp := readerSp l ds0
  have spEq : sp = c.rsp+96 := by change readerSp l ds0 = _; rw [show c.rsp = _ from regs.rsp]; bv_omega
  have win := item.room.window
  have low := win.low
  have high := win.high
  have view := (item.returnedState post).view
  have shell := push.space.trans view
  have rd {a n} : Readable c.mem a n → Readable k a n := Musl.Stdio.Exit.readableOfSpace shell
  have fsys : k.fileSystem = c.mem.fileSystem := by
    obtain ⟨back,eqn⟩ := push.eq
    rw [eqn]; exact (item.returnedState post).tree.trans item.state.tree.symm
  have tls : Musl.errnoSlotOf c.args c.mem = 0x4180ac := by
    change memLoad c.mem (word c.args 53) 64 + 0x34 = _
    rw [regs.fs,mem,frame.statics.tls.2]; decide
  have scratch : (c.rsp-256).toNat = c.rsp.toNat-256 := win.at_ (k:=256) (by decide)
  have base : (c.rsp-2208).toNat = c.rsp.toNat-2208 := win.base
  have floor : 0x419000 ≤ c.rsp.toNat-2208 := by
    have h := frame.statics.floor
    have spNat := rsp_sub_toNat (a:=readerSp l ds0) (k:=96) (by omega)
    change (readerSp l ds0 - 96).toNat = _ at spNat
    rw [show c.rsp = _ from regs.rsp,spNat]; omega
  have endDst := item.room.destHigh
  have cell {a : Ptr} {bits : Nat} (r : Readable c.mem a (bits/8))
      (stack : NumDisjoint (a,bits/8) (c.rsp-256,256))
      (file : NumDisjoint (a,bits/8) (Fread.fp c,allocationBytes))
      (dest : NumDisjoint (a,bits/8) (Fread.dst c,(Fread.size c).toNat))
      (errno : NumDisjoint (a,bits/8) (0x4180ac,4))
      (slot : NumDisjoint (a,bits/8) (c.rsp,8)) :
      memLoad k a bits = memLoad c.mem a bits := by
    apply Eq.trans (push.load_disj (win.injective.of_space view) r.1 (by
      intro q h; obtain rfl := List.mem_singleton.mp h
      exact ⟨by change c.rsp.toNat+8 ≤ _; omega,slot⟩))
    apply (item.frameAtReturn post).load (Basic.Frame.Mapped.of_readable r)
    intro q h
    simp only [Basic.Frame.freadWrites,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact win.injective.apart r.1 (win.readAt (k:=256) (n:=256) (by decide) (by decide)).1 stack
    · exact win.injective.apart r.1 item.room.allocated.1 file
    · exact win.injective.apart r.1 item.room.destWrite.1 dest
    · apply win.injective.apart r.1 item.state.tls.errnoWrite.1
      change NumDisjoint _ (Musl.errnoSlotOf c.args c.mem,4)
      rw [tls]; exact errno
  have stackCell {a : Ptr} {bits : Nat}
      (within : c.rsp.toNat-2208 ≤ a.toNat ∧ a.toNat+bits/8 ≤ c.rsp.toNat+488)
      (out : a.toNat+bits/8 ≤ c.rsp.toNat-256 ∨ c.rsp.toNat+8 ≤ a.toNat)
      (lo : a.toNat+bits/8 ≤ c.rsp.toNat+24) : memLoad k a bits = memLoad c.mem a bits := by
    have w : Within (a,bits/8) (windowRange c.rsp 2208 488) := by
      change (c.rsp-2208).toNat ≤ a.toNat ∧ a.toNat+bits/8 ≤ (c.rsp-2208).toNat + (2208+488)
      rw [base]; constructor <;> omega
    exact cell (win.read.sub w.1 w.2)
      (by unfold NumDisjoint; dsimp only; rw [scratch]; omega)
      (NumDisjoint.within w ⟨Nat.le_refl _,Nat.le_refl _⟩ item.room.offStack.symm)
      (.inl (Nat.le_trans lo aboveSpill))
      (.inr (by change 0x4180ac+4 ≤ a.toNat; omega))
      (by unfold NumDisjoint; dsimp only; omega)
  have static {a : Ptr} {bits : Nat} (read : Readable c.mem a (bits/8))
      (bot : 0x416fa0 ≤ a.toNat) (top : a.toNat+bits/8 ≤ 0x4180ac) :
      memLoad k a bits = memLoad c.mem a bits := by
    obtain ⟨_,_,_,heap,_,_,_,_,stdio,_⟩ := frame.files
    obtain ⟨_,own,_,_⟩ := stdio.heapFiles ⟨Fread.fp c,.checkpoint⟩ (by simp)
    have cut : CheckpointSlot l ds0 H0 (atPrefix l ds0) := frame.cut0.extra
    have fixed : FileHeap.Foreign (heapEnv l) a (bits/8) :=
      ⟨_,cut.locals.layout.dataSeg,bot,by change a.toNat+bits/8 ≤ _; exact Nat.le_trans top (by decide)⟩
    apply cell read (.inl (by change a.toNat+bits/8 ≤ (c.rsp-256).toNat; rw [scratch]; omega))
      (alloc_foreign heap.inv own fixed).symm (.inl (by change a.toNat+bits/8 ≤ (Fread.dst c).toNat; omega)) (.inl top) (.inl (by change a.toNat+bits/8 ≤ c.rsp.toNat; omega))
  have sentinel (j n : Nat) (sub : (sp+24) - BitVec.ofNat 64 j = c.rsp - BitVec.ofNat 64 n)
      (hn : 257 ≤ n ∧ n ≤ 2208) :
      memLoad k ((sp+24)-BitVec.ofNat 64 j) 8 = memLoad c.mem ((sp+24)-BitVec.ofNat 64 j) 8 := by
    rw [sub]
    have addr := win.at_ (k:=n) hn.2
    apply stackCell <;> rw [addr] <;> omega
  have cut : CheckpointSlot l ds0 H0 (atPrefix l ds0) := frame.cut0.extra
  have pathHigh : c.rsp.toNat+488 ≤ path.toNat := by
    let top := (reg (atPrefix l ds0) .rsp + 24) + 968
    have addr : c.rsp = top - BitVec.ofNat 64 1088 := by
      rw [show c.rsp = _ from regs.rsp]; unfold readerSp top; bv_omega
    have val := cut.locals.heap.window.at_ (k:=1088) (by decide)
    have bound : top.toNat ≤ path.toNat := cut.modelPath.2.2.2.2.1
    have deep : 32712 ≤ top.toNat := cut.locals.heap.window.low
    dsimp only [top] at bound deep
    rw [addr,val]; omega
  obtain ⟨_,_,_,_,_,_,_,_,stdio,_⟩ := frame.files
  obtain ⟨_,own,_,_⟩ := stdio.heapFiles ⟨Fread.fp c,.checkpoint⟩ (by simp)
  have keep : (path,8) ∈ p.a.keep := by
    obtain ⟨_,_,eqn⟩ := ctx; rw [eqn]; exact List.mem_cons_self
  have apart : NumDisjoint (path,8) (Fread.fp c,allocationBytes) := by
    obtain ⟨r,hr,_,le,hi⟩ := p.heap.inv.1.allocsGroup _ own
    exact NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨le,hi⟩
      (keepRange_apart ((p.heap.keepAfterAtLeastOne _ keep).1 _ hr))
  obtain ⟨pathRead,pathValue,pathBytes,unmapped⟩ := before.path
  have pathLoad := cell (bits:=64) pathRead (.inr (by change (c.rsp-256).toNat+256 ≤ path.toNat; rw [scratch]; omega))
    apart (.inr (Nat.le_trans endDst pathHigh)) (.inr (by change 0x4180ac+4 ≤ path.toNat; omega))
    (.inr (by change c.rsp.toNat+8 ≤ path.toNat; omega))
  have spill : memLoad k (c.rsp+16) 64 = memLoad c.mem (c.rsp+16) 64 := by
    have addr : (c.rsp+16).toNat = c.rsp.toNat+16 := toNat_add_ofNat high (i:=16) (by decide)
    apply stackCell <;> rw [addr] <;> omega
  refine ⟨?_,⟨?_,?_⟩,⟨rd pathRead,pathLoad.trans pathValue,?_,unmapped.of_view shell fsys⟩,
    Musl.Stdio.Exit.writableOfSpace shell before.groupWrite,?_,(static before.shutdown.tid (by decide) (by decide)).trans before.tid⟩
  · rw [show c.rsp = _ from regs.rsp] at spill; exact spill.trans before.spill
  · exact (sentinel 1729 1609 (by rw [spEq]; bv_omega) (by decide)).trans before.sent.1
  · exact (sentinel 1217 1097 (by rw [spEq]; bv_omega) (by decide)).trans before.sent.2
  · rw [shell]; exact pathBytes.ofLoad rfl shell pathLoad
  · exact ⟨⟨rd before.shutdown.fini.1,(static before.shutdown.fini.1 (by decide) (by decide)).trans before.shutdown.fini.2⟩,
      ⟨rd before.shutdown.weak.1,(static before.shutdown.weak.1 (by decide) (by decide)).trans before.shutdown.weak.2⟩,
      ⟨rd before.shutdown.lock.1,(static before.shutdown.lock.1 (by decide) (by decide)).trans before.shutdown.lock.2⟩,
      rd before.shutdown.tid,rd before.shutdown.flag⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
