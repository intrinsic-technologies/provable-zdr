import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillKernel
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointRefillOffset
import ProvableZdr.Llama2c.ReadCheckpoint.RefillLoop
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackAccess
import ProvableZdr.Llama2c.Musl.Stdio.FreadTimer

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

private theorem timerReadCurrent {a o rs} (p : ReadFile.timerSpec.post a o rs) (r : ReadFile.TimerReady a) :
    o.store.current=a.caller.mem.current := by
  obtain ⟨start,nominal,prior,core,finalTimes,_⟩ := p
  apply finalTimes.memory.2.2.1.trans
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := core
  obtain ⟨_,stores,_⟩ := actual.writes r.scratch (ReadFile.Across.of_dataAfter prior inc cur data back)
  exact (currentOfKept stores).trans (back.current.trans (data.current.trans
    (inc.current.trans (prior.memory.2.2.1.trans (currentOfKept (ReadRequest.frame a.caller a.buf))))))

theorem RefillState.timerRoom {c above initial inode pages body m n} (here : RefillState c above initial inode pages body m true)
    (h : HeaderRoom c above) (lt : n.toNat<(Fread.size c).toNat) (size : (Fread.size c).toNat≤28)
    (inodeFile : RegularTmpfs initial.external.fileSystem inode)
    (length : body.length=Spec.Llama2c.bodyLen)
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.Timer.RefillRoom c n m := by
  have mode := h.modeRoom here.view
  refine ⟨mode,⟨.checkpoint,.inl rfl,here.file⟩,h.modeFrame here.view,?_⟩
  intro o oriented _ v loop d child
  have live := here.oriented h oriented child
  have fsEq := callbackFS loop child
  have tls : Tls d.mem (word d.args 53) c.rsp 2208 above := fsEq ▸ live.tls
  obtain ⟨sp,cur,_⟩ := live.sys.space
  obtain ⟨pos,bound,offset⟩ := live.position
  have selected : Memory.space d.mem=sp := by simp [Memory.space,cur]
  have source := h.callbackSourceOfMetadata child live.view lt size live.sys cur live.single (selected ▸ live.fresh) offset
    (live.tree ▸ inodeFile) live.image length bound buffer stack
  obtain ⟨src,_,_⟩ := source
  have entry := h.callbackEntry here.view here.file oriented child lt
  let a : ReadFile.Activation := ⟨d,checkpointBuf c,3,sp,_,pages,src⟩
  refine ⟨a,rfl,⟨entry.1,(h.callbackLayout child live.view lt).layout,h.callbackScratch child live.view lt tls
    (fsEq ▸ live.tpFile) (fsEq ▸ live.errnoFile),entry.2.1,live.sys.ready.quiet,fun t _ => live.sys.ready.noHandler t _⟩,
    h.callbackFrame child live.view lt (callbackPreparedTls child (h.window.of_space live.view) tls).1.errnoOut⟩

theorem RefillState.afterTimerStep {c above initial inode pages body n m a o rs}
    (here : RefillState c above initial inode pages body m true)
    (h : HeaderRoom c above) (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (step : Fread.Timer.RefillStep c n m a o rs)
    (bound : n.toNat≤(Fread.size c).toNat) :
    (n+word o.values 0).toNat≤(Fread.size c).toNat ∧ RefillState c above initial inode pages body o.store true := by
  obtain ⟨mode,oriented,v,loop,child⟩ := step.oriented
  have live := here.oriented h oriented child
  have more : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound
    intro eq
    have same : Fread.size c=n := BitVec.eq_of_toNat_eq eq.symm
    apply step.ready.input.positive
    rw [child.count,same,BitVec.sub_self]; rfl
  have fsEq := callbackFS loop child
  have fd : a.fd=3 := by
    have eq := step.ready.input.descriptor
    rw [child.file,live.file.descriptor] at eq
    exact eq.symm
  have buf : a.buf=checkpointBuf c := by
    have eq := step.ready.input.buffer
    rw [child.file,live.file.buf] at eq; exact eq.symm
  have room := h.callbackAccess child live.view more whole (fsEq ▸ live.tls) (fsEq ▸ live.tpFile)
    (fsEq ▸ live.tpErrno) (fsEq ▸ live.errnoFile)
  have writable (r : Range) (hr : r∈ReadFile.footprint a.caller a.buf) := room.1 r (buf ▸ hr)
  have extra : ReadFile.ScratchApart a.caller a.buf := buf ▸ room.2
  have fileAfter := ReadFile.timerPostStream step.result step.ready (child.file ▸ live.file) (.inl rfl) extra
  have after := ReadFile.timerPostMemory step.result step.ready
  obtain ⟨pos,low,off⟩ := live.position
  have src := off.sourceFields live.image fd
  obtain ⟨fetched,_,le,delivered,new⟩ := off.afterTimerRead fd step.result step.ready
  rw [src.2.2.1] at le
  have k := live.toRefillKernel.afterTimerRead step.result step.ready (fun r hr => (writable r hr).1)
  have remainder : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  have end_ := (Fread.size c).isLt
  have amount := Nat.min_le_right fetched (word a.caller.args 2).toNat
  rw [←delivered,remainder] at amount
  constructor
  · rw [BitVec.toNat_add_of_lt (by omega)]; omega
  · apply live.move k after.1 (child.file ▸ fileAfter) trivial ⟨pos+fetched,by omega,new⟩ (timerReadCurrent step.result step.ready)
    unfold Musl.errnoSlot
    rw [after.2 (word c.args 53) 64 live.tls.fsRead.1 (fun r hr => fsEq ▸ (writable r hr).2)]

/-- The loop invariant and count bound after every accepted sequence of
regular reads, including partial vector copies and scalar read-ahead. -/
theorem RefillState.timerHistory {c above initial inode pages body n m log}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (past : Fread.Timer.History c n m log) :
    n.toNat≤(Fread.size c).toNat ∧ RefillState c above initial inode pages body m true := by
  induction past with
  | start copied =>
    exact ⟨by rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..,
      start.buffered h en copied below statics⟩
  | next _ step _ ih => exact RefillState.afterTimerStep ih.2 h whole step ih.1

/-- Refills for all five header sites from their entry memory. -/
theorem RefillState.timerRegular {c above initial inode pages body}
    (start : RefillState c above initial inode pages body c.mem true) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (ret : c.Returnable) (df : c.args[22].get 1=0)
    (size : (Fread.size c).toNat≤28) (inodeFile : RegularTmpfs initial.external.fileSystem inode)
    (length : body.length=Spec.Llama2c.bodyLen)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.Timer.RegularReady c :=
  ⟨en,ret,h.layout,df,fun _ _ _ past more =>
    (start.timerHistory h whole en below statics past).2.timerRoom h more size inodeFile length buffer stack⟩

end ProvableZdr.Llama2c.ReadCheckpoint
