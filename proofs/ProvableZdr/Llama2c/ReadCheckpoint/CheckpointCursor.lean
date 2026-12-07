import ProvableZdr.Llama2c.ReadCheckpoint.CursorHistory
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointItemBytes

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

private theorem expiryTable {m k} (h : TimersExpired m k) : k.currentFileTable? = m.currentFileTable? := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timerTable {a o rs} (p : ReadFile.timerSpec.post a o rs) (r : ReadFile.TimerReady a) :
    o.store.currentFileTable? = a.caller.mem.currentFileTable? := by
  obtain ⟨_,_,prior,core,times,_⟩ := p
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := core
  obtain ⟨_,stores,_⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact (expiryTable times).trans ((ReadFile.KernelFrame.kept stores).table.trans
    ((Close.phase_table back (data.current.trans cur)).trans (data.kernelFrame.table.trans
      ((Close.phase_table inc (inc.current.symm.trans cur)).trans ((expiryTable prior).trans
        (ReadFile.KernelFrame.kept (frame a.caller a.buf)).table)))))

/-- A refill which finishes the item leaves precisely the unconsumed suffix in the FILE. -/
theorem BufferCursor.fromTimerFill {c above initial inode pages body n m a o rs pos}
    (here : RefillState c above initial inode pages body m true) (h : HeaderRoom c above)
    (step : Fread.Timer.RefillStep c n m a o rs) (lt : n.toNat<(Fread.size c).toNat)
    (offset : AtOffset m inode (pos+n.toNat))
    (full : word o.values 0=word a.caller.args 2) :
    BufferCursor o.store (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  obtain ⟨oriented,mode,v,loop,ch⟩ := step.oriented
  have live := here.oriented h mode ch
  have push : KeptBytes oriented.store a.caller.mem [(Fread.childSlot c,8)] := ch.memory ▸ KeptBytes.store _ _ _
  have off := (offset.kept mode.frame).kept push
  have fd : a.fd=3 := by
    have e := step.ready.input.descriptor; rw [ch.file,live.file.descriptor] at e; exact e.symm
  have buf : a.buf=checkpointBuf c := by
    have e := step.ready.input.buffer; rw [ch.file,live.file.buf] at e; exact e.symm
  obtain ⟨_,start,size,table⟩ := off.sourceFields live.image fd
  have sep := h.fillApart ch live.view lt
  obtain ⟨before,answers,k,log,positive,requested,available,last,first,ending,bytes⟩ :=
    ReadFile.timerPostLookahead step.result step.ready full (buf ▸ sep)
  obtain ⟨_,_,prior,core,_,_⟩ := step.result
  obtain ⟨_,_,obs,ans,tid,_,_,_,_,_,rec,cur,inc,_⟩ := core
  have eq := congrArg (fun l : Fread.Log => l.head?.map Prod.fst) (log.symm.trans rec)
  change some before=some obs at eq
  cases Option.some.inj eq
  have fr := ReadRequest.frame a.caller a.buf
  have pre := live.toRefillKernel.kept fr (by
    intro r hr; obtain ⟨i,rfl⟩ := callbackSpills ch r hr
    exact (h.window.of_space live.view).writeAt (by have := i.isLt; omega) (by omega))
  have disk := ((pre.expired prior).phase inc (inc.current.symm.trans cur)).image
  have next := AtOffset.returned off fd (timerTable step.result step.ready) last
  rw [ch.file] at first ending
  change field o.store (Fread.fp c) 8 64=_ at first
  change field o.store (Fread.fp c) 16 64=_ at ending
  have need := (callbackPositions ch h.destWrite.1 lt).2.2.1
  have cap : k≤directLength a.caller+1024 := requested
  have span : (field o.store (Fread.fp c) 16 64-field o.store (Fread.fp c) 8 64).toNat=k-directLength a.caller-1 := by
    rw [first,ending]
    have cancel : a.buf+BitVec.ofNat 64 (k-directLength a.caller)-(a.buf+1)=BitVec.ofNat 64 (k-directLength a.caller)-1 := by bv_omega
    have small : (BitVec.ofNat 64 (k-directLength a.caller)).toNat=k-directLength a.caller := Nat.mod_eq_of_lt (by omega)
    rw [cancel,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [small]; change 1≤_; omega)),small]; rfl
  have avail : k≤(Spec.Llama2c.ckptBytes body).length-(pos+n.toNat) := by
    calc k ≤ a.size-a.source.file.file.openFile.offset := available
         _ = _ := by rw [start,size]
  have beg : pos+n.toNat≤(Spec.Llama2c.ckptBytes body).length := by omega
  constructor
  · rw [span]; omega
  · rw [span,show pos+(Fread.size c).toNat+(k-directLength a.caller-1)=pos+n.toNat+k from by omega]; exact next
  · intro i hi
    rw [span] at hi
    rw [first,BitVec.add_assoc,show (1 : Ptr)+BitVec.ofNat 64 i=BitVec.ofNat 64 (1+i) from (BitVec.ofNat_add ..).symm]
    rw [bytes (1+i) (by omega),start]
    have readPages := congrArg (fun ps => FileContents.byte ps before.external.backing (pos+n.toNat+(directLength a.caller+(1+i)))) table
    rw [readPages]
    have idx : pos+n.toNat+(directLength a.caller+(1+i))=pos+(Fread.size c).toNat+i := by omega
    rw [idx,disk.byte _ (by omega),List.getElem?_eq_getElem (by omega),Option.getD_some]

/-- Advance the stream at a successful item boundary, also when the entire item was already buffered. -/
theorem RefillState.timerCompletedCursor {c above initial inode pages body m log pos n}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (cursor : BufferCursor c.mem (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos)
    (history : Fread.Timer.History c n m log) (finish : n=Fread.size c) :
    BufferCursor m (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  cases history with
  | start copied => exact finish ▸ cursor.buffered h copied
  | @next n m prior a o log earlier step positive =>
    obtain ⟨bound,live⟩ := start.timerHistory h whole en below statics earlier
    obtain ⟨_,_,_,_,child⟩ := step.oriented
    have lt : n.toNat<(Fread.size c).toNat := by
      apply Nat.lt_of_le_of_ne bound
      intro eq; apply step.ready.input.positive
      rw [child.count,BitVec.eq_of_toNat_eq eq,BitVec.sub_self]; rfl
    obtain ⟨bs,actual,_⟩ := earlier.contents (start.timerDestRoom h whole en below statics)
    have off := (start.timerDelivered h whole en below statics fits cursor.prefix.1 cursor.prefix.2 actual).2.2.2 lt
    apply BufferCursor.fromTimerFill live h step lt off
    rw [child.count,←finish]; bv_omega

theorem BufferCursor.expired {m k fp id bytes pos} (cursor : BufferCursor m fp id bytes pos)
    (times : TimersExpired m k) : BufferCursor k fp id bytes pos := by
  have load := Musl.memLoad_of_memory times.memory.1 times.memory.2.1
  have first : field k fp 8 64=field m fp 8 64 := load _ _
  have last : field k fp 16 64=field m fp 16 64 := load _ _
  constructor
  · simpa only [first,last] using cursor.valid
  · simpa only [first,last] using cursor.offset.expired times
  · rw [first,last]
    intro i hi
    apply Eq.trans _ (cursor.contents i hi)
    simpa [memLoad] using congrArg UInt8.ofBitVec (load (field m fp 8 64+BitVec.ofNat 64 i) 8)

theorem RefillState.timerReturnedCursor {c above initial inode pages body o log pos}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (fits : pos+(Fread.size c).toNat≤(Spec.Llama2c.ckptBytes body).length)
    (cursor : BufferCursor c.mem (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) pos)
    (post : Fread.Timer.regularSpec.post c o log) (one : word o.values 0=1) :
    BufferCursor o.store (Fread.fp c) inode (Spec.Llama2c.ckptBytes body) (pos+(Fread.size c).toNat) := by
  obtain ⟨nominal,_,result,_,times,same⟩ := post
  have values := congrArg (fun x : Fdopen.Out => x.values) same
  change o.values=nominal.values at values
  rw [values] at one
  cases result with
  | full past _ =>
    exact (start.timerCompletedCursor h whole en below statics fits cursor past rfl).expired times
  | sticky _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim
  | stopped _ _ _ _ _ zero => exact ((by decide : (1 : Ptr)≠0) (one.symm.trans zero)).elim

end ProvableZdr.Llama2c.ReadCheckpoint
