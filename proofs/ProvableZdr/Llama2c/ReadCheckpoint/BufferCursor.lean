import ProvableZdr.Llama2c.ReadCheckpoint.HeaderBytes
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileLookahead

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng ReadRequest

/-- The descriptor is ahead of the stream's logical position by the
unconsumed bytes between rpos and rend, and those bytes are the inode suffix. -/
structure BufferCursor (m : KernelData) (fp : Ptr) (id : FileId) (bytes : List UInt8) (pos : Nat) : Prop where
  valid : pos+(field m fp 16 64-field m fp 8 64).toNat≤bytes.length
  offset : AtOffset m id (pos+(field m fp 16 64-field m fp 8 64).toNat)
  contents : ∀ i<(field m fp 16 64-field m fp 8 64).toNat,
    memByte m (field m fp 8 64+BitVec.ofNat 64 i)=(bytes[pos+i]?).getD 0

theorem HeaderRoom.fillApart {c above d m v n} (h : HeaderRoom c above) (ch : Fread.DataChild c n v m d)
    (view : Memory.space d.mem=Memory.space c.mem) (lt : n.toNat<(Fread.size c).toNat) :
    ∀ r∈ReadFile.fillWrites d, Apart d.mem (checkpointBuf c) 1024 r.1 r.2 := by
  have geo := (h.callbackLayout ch view lt).layout
  have win := h.window.of_space view
  have all : (Fread.fp c).toNat+1264≤Memory.userLimit := h.allocated.1
  have buf : (checkpointBuf c).toNat=(Fread.fp c).toNat+240 := toNat_add_ofNat h.allocated.1 (by decide : 240<allocationBytes)
  have f : (word d.args 7+8).toNat=(Fread.fp c).toNat+8 := by rw [ch.file]; exact toNat_add_ofNat h.allocated.1 (by decide : 8<allocationBytes)
  have gap := h.offStack
  change (Fread.fp c).toNat+1264≤(c.rsp-BitVec.ofNat 64 2208).toNat ∨
    (c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)≤(Fread.fp c).toNat at gap
  rw [win.base] at gap
  have low := win.low
  have ds := h.destLow
  have de := h.destHigh
  have dl := h.destWrite.1
  obtain ⟨_,_,_,last⟩ := callbackPositions ch dl lt
  intro r hr
  simp only [ReadFile.fillWrites,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact (geo.slots 8 _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm
  · apply win.injective.apart (by omega) (by dsimp only; omega)
    change (checkpointBuf c).toNat+1024≤(word d.args 7+8).toNat ∨ (word d.args 7+8).toNat+16≤(checkpointBuf c).toNat; omega
  · apply win.injective.apart (by omega) (by dsimp only; omega)
    change (checkpointBuf c).toNat+1024≤(word d.args 7+8).toNat ∨ (word d.args 7+8).toNat+8≤(checkpointBuf c).toNat; omega
  · apply win.injective.apart (by omega) geo.destination.1
    change (checkpointBuf c).toNat+1024≤(ReadReply.lastByte d).toNat ∨ (ReadReply.lastByte d).toNat+1≤(checkpointBuf c).toNat; omega

theorem AtOffset.returned {a : ReadFile.Activation} {o : Fdopen.Out} {id pos n}
    (at_ : AtOffset a.caller.mem id pos) (fd : a.fd=3) (tableEq : o.store.currentFileTable? = a.caller.mem.currentFileTable?)
    (final_ : o.store.openFiles.openFiles.get? a.source.file.file.entry.openFileId=some
      {a.source.file.file.openFile with offset:=a.source.file.file.openFile.offset+n}) :
    AtOffset o.store id (pos+n) := by
  obtain ⟨table,entry,selected,slot,opened⟩ := at_
  cases Option.some.inj (a.source.file.selected.symm.trans selected)
  have src := a.source.file.file.descriptorPresent
  have three : a.fd.toNat=3 := congrArg BitVec.toNat fd
  rw [a.source.descriptor] at src
  have src' : a.source.file.table.descriptors.get? 3=some a.source.file.file.entry := three ▸ src
  have eq := Option.some.inj (src'.symm.trans slot)
  have desc := a.source.file.file.openFilePresent
  rw [eq,opened] at desc
  have old := (Option.some.inj desc).symm
  refine ⟨_,entry,tableEq.trans selected,slot,?_⟩
  rw [eq,old] at final_
  exact final_

/-- A refill which finishes the item leaves precisely the unconsumed suffix in the FILE. -/
theorem BufferCursor.fromFill {c above initial inode pages body n m a o rs pos}
    (here : RefillState c above initial inode pages body m) (h : HeaderRoom c above)
    (step : Fread.RefillStep c n m a o rs) (lt : n.toNat<(Fread.size c).toNat)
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
    step.result.lookahead step.ready full (buf ▸ sep)
  obtain ⟨_,_,obs,ans,tid,_,_,_,_,_,rec,cur,inc,_⟩ := step.result
  have eq := congrArg (fun l : Fread.Log => l.head?.map Prod.fst) (log.symm.trans rec)
  change some before=some obs at eq
  cases Option.some.inj eq
  have fr := ReadRequest.frame a.caller a.buf
  have pre := live.toRefillKernel.kept fr (by
    intro r hr; obtain ⟨i,rfl⟩ := callbackSpills ch r hr
    exact (h.window.of_space live.view).writeAt (by have := i.isLt; omega) (by omega))
  have disk := (pre.phase inc (inc.current.symm.trans cur)).image
  have next := AtOffset.returned off fd (step.result.kernelFrame step.ready).table last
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

end ProvableZdr.Llama2c.ReadCheckpoint
