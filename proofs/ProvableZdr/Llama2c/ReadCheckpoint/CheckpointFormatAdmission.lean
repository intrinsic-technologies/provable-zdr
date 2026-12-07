import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFormatSaved
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointLiteralAdmission

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img WriteRequest Llama2c.Calls Mallocng Spec Composition Composition.CallLegs Llama2c.Main.Exit
open ProvableZdr.Llama2c.RunState.Machine Composition.Concrete

set_option maxRecDepth 6000 in
/-- The live diagnostic data starts 120 bytes above the writer's RSP. The
    iovec array and register spills are below it. The second iovec is empty. -/
theorem checkpointMessageSource {p vf : Call} {mid writer sp}
    (past : Print.Arrived p true vf) (win : Window mid.store p.rsp 2208 8)
    (flush : Vfprintf.FlushAt vf mid writer) (_room : CheckpointFlush vf mid.store)
    (buffer : base writer=Vfprintf.scratchBuffer vf)
    (amount : (buffered writer).toNat=22)
    (shape : entries writer=diagnosticBuffers (base writer) 22 true)
    (user : p.rsp.toNat≤AddressSpace.userAddressLimit)
    (selected : writer.mem.currentSpace?=some sp)
    (allocated : ∀ a bp off, Memory.location (Memory.space writer.mem) a=some (bp,off) → bp<writer.mem.backing.nextPage) :
    Source writer sp ∧ Window writer.mem writer.rsp 992 8 := by
  have push : KeptBytes mid.store writer.mem [(Vfprintf.coreSlot vf,8)] :=
    flush.memory ▸ KeptBytes.store _ _ _
  have vsp : vf.rsp=p.rsp-224 := past.child.stack
  have ws : writer.rsp=p.rsp-BitVec.ofNat 64 640 := by
    rw [flush.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vsp]; bv_omega
  have wn : writer.rsp.toNat=p.rsp.toNat-640 := ws ▸ win.at_ (k:=640) (by decide)
  have w : Window writer.mem writer.rsp 1568 648 :=
    ws ▸ (win.of_space push.space).lower (d:=640) (by decide)
  have low := w.low
  have high := w.high
  have buf : base writer=writer.rsp+120#64 := by
    rw [buffer,flush.sp]; unfold Vfprintf.scratchBuffer Vfprintf.coreSlot; bv_omega
  have bn : (base writer).toNat=writer.rsp.toNat+120 := by
    rw [buf]; exact toNat_add_ofNat high (show 120<648 by decide)
  have count : WriteRequest.count writer=0 := flush.count
  have ne : pos writer≠base writer := by intro eq; simp [buffered,eq] at amount
  have count22 : byteCount writer=22 := by unfold byteCount; rw [amount,count]; rfl
  change entries writer=[⟨(base writer).toNat,22⟩,⟨0,0⟩] at shape
  have below := win.low
  refine ⟨⟨selected,allocated,?_,?_,?_,?_,?_⟩,w.shrink (by decide) (by decide)⟩
  · rw [shape]; simp only [iovAddr,ite_eq_right ne,List.length_cons,List.length_nil]
    change (writer.rsp-BitVec.ofNat 64 88).toNat+32≤_
    rw [w.at_ (k:=88) (by decide)]; omega
  · intro v hv; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · change (base writer).toNat+22≤_; omega
    · decide
  · intro v hv; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · change Readable writer.mem (BitVec.ofNat 64 (base writer).toNat) 22
      rw [Musl.Fmt.Scan.ofNat_toNat64]; apply w.read.sub <;> rw [w.base] <;> omega
    · exact ⟨Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · intro v hv r hr; rw [shape] at hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · obtain ⟨k,limit,len,at_⟩ := slotsIn (below:=112) (above:=8) writer rfl (by decide) (by decide) _ r hr
      have addr := w.at_ (k:=k) (by omega)
      change Apart writer.mem (BitVec.ofNat 64 (base writer).toNat) 22 r.1 r.2
      rw [Musl.Fmt.Scan.ofNat_toNat64]
      apply w.injective.apart (by omega) (by rw [at_,addr]; omega)
      exact .inr (by dsimp only; rw [at_,addr]; omega)
    · exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  · rw [count22]; decide

structure CheckpointWriteAdmission {v m h} (p : @CheckpointWritePacket v m h) (l : Launch) : Prop where
  source : ∃ sp, Source p.writer sp
  scratch : Scratch p.writer
  environment : PipeWrite.Environment p.writer 2 l.ports.sink
  window : Window p.writer.mem p.writer.rsp 992 8
  floor : 0x419000≤p.writer.rsp.toNat-992
  errno : Musl.errnoSlot (prepared p.writer) (word p.writer.args 53)=0x4180ac
  lowRet : p.writer.ret.toNat<Memory.userLimit
  stdout : field (prepared p.writer) Musl.Stdio.stdout 40 64=field (prepared p.writer) Musl.Stdio.stdout 56 64

set_option maxRecDepth 8000 in
theorem checkpointWriteAdmission {l : Launch} {v s h} (p : @CheckpointWritePacket v s.external h)
    (saves : CheckpointSaved p) (common : DiagnosticCommon v s.external) (data : DiagnosticMessage l v s 22)
    (pipes : PipeFrame l s) (current : s.external.current=some l.tid) (kf : KernelFacts l s) :
    CheckpointWriteAdmission p l := by
  obtain ⟨ws,prior⟩ := saves.edits
  have flush := p.flush
  have pushed : KeptBytes p.mid.store p.writer.mem [(Vfprintf.coreSlot h.vf,8)] := flush.memory ▸ KeptBytes.store ..
  have edit := prior.trans pushed
  have sys := (heapSysOfKernel kf).of_kept edit
  obtain ⟨sp,selected,_⟩ := sys.space
  have ps : h.caller.rsp=slot v := h.callerArgs.2.2.2.2.1
  have win := saves.window
  obtain ⟨src,w⟩ := checkpointMessageSource h.arrived win flush p.room p.vector.1
    (by rw [p.vector.2.1]; decide) (p.vector.1 ▸ p.vector.2.2)
    (ps ▸ data.top) selected sys.allocated.mapped
  have vsp : h.vf.rsp=h.caller.rsp-224 := h.arrived.child.stack
  have rsp : p.writer.rsp=h.caller.rsp-640 := by
    rw [flush.sp]; unfold Vfprintf.coreSlot Vfprintf.base; rw [vsp]; bv_omega
  have n : p.writer.rsp.toNat=h.caller.rsp.toNat-640 := rsp ▸ win.at_ (k:=640) (by decide)
  have low : 0x419000≤h.caller.rsp.toNat-2208 := ps ▸ common.floor
  have bottom : 0x419000≤p.writer.rsp.toNat-992 := by omega
  have fs : word p.writer.args 53=0x418078 := (congrArg Prod.fst flush.ctrl).trans
    ((congrArg Prod.fst h.arrived.child.saved.2.2.2.2.2.2).trans
      ((congrArg (Value.get 64) (h.callerArgs.2.2.2.2.2.get 53 (by decide) (by decide))).trans common.fs))
  have loads (a : Ptr) (bits : Nat) (lim : a.toNat+bits/8≤0x419000)
      (away : NumDisjoint (a,bits/8) (stderr,Musl.Stdio.fileBytes)) :
      memLoad p.writer.mem a bits=memLoad s.external a bits := by
    apply (pushed.load_disj p.room.stack.injective (Nat.le_trans lim (by decide)) ?_).trans (saves.loads _ _ lim away)
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact ⟨p.room.stack.high,.inl (by change a.toNat+bits/8≤(Vfprintf.coreSlot h.vf).toNat; rw [←flush.sp]; omega)⟩
  have self := (loads 0x418078 64 (by decide) (.inr (by decide))).trans common.tls.2
  have err : Musl.errnoSlot p.writer.mem (word p.writer.args 53)=0x4180ac := by rw [Musl.errnoSlot,fs,self]; decide
  have tls : Tls p.writer.mem (word p.writer.args 53) p.writer.rsp 992 8 :=
    ⟨fs ▸ edit.readable common.tls.1,fs ▸ ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩,
     err ▸ edit.writable data.errnoWrite,err ▸ ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩⟩
  have lastErr : Musl.errnoSlot (prepared p.writer) (word p.writer.args 53)=0x4180ac := by
    unfold Musl.errnoSlot; rw [w.loadOut (frame p.writer) (slotsIn p.writer rfl (by decide) (by decide) _) tls.fsOut]; exact err
  have size : byteCount p.writer=22 := by rw [←PipeWrite.entries_sum,p.vector.2.2]; rfl
  have sink := PipeWrite.Sink.ofFrame pipes current (.inr rfl) data.sinkBudget
  have after : PipeWrite.Sink p.writer.mem 2 l.ports.sink 22 := by
    obtain ⟨back,eq⟩ := edit.eq
    rw [eq]; obtain ⟨⟨table,selected,d,number,opened⟩,queue,reader⟩ := sink
    exact ⟨⟨table,selected,{d with openFilePresent:=d.openFilePresent},number,opened⟩,queue,reader⟩
  have ret : p.writer.ret=Vfprintf.writePC := by
    unfold Call.ret; rw [flush.sp,flush.memory]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ p.room.call.push
  have global (off : Nat) (fit : off=40 ∨ off=56) :
      field (prepared p.writer) Musl.Stdio.stdout off 64=field s.external Musl.Stdio.stdout off 64 := by
    unfold field
    rcases fit with rfl|rfl
    all_goals apply (w.loadOut (frame p.writer) (slotsIn p.writer rfl (by decide) (by decide) _)
        ⟨by decide,.inl (Nat.le_trans (by decide) bottom)⟩).trans (loads _ _ (by decide) (.inr (by decide)))
  exact ⟨⟨sp,src⟩,directScratch w (by decide) tls,
    ⟨size ▸ after,size ▸ (by decide),sys.ready.quiet,fun tid _ => sys.ready.noHandler tid _,sys.ready.kvm⟩,
    w,bottom,lastErr,ret ▸ (by decide), (global 40 (.inl rfl)).trans
      ((data.table.windows Musl.Stdio.stdout (.inr (.inl rfl))).2.1.trans (global 56 (.inr rfl)).symm)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
