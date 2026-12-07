import ProvableZdr.Llama2c.ReadCheckpoint.RefillLoop
import ProvableZdr.Llama2c.ReadCheckpoint.CallbackAccess
import ProvableZdr.Llama2c.ReadCheckpoint.FirstHeader

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Llama2c.Calls Mallocng

private theorem readCurrent {a o rs} (p : ReadFile.Post a o rs) (r : ReadFile.Ready a) :
    o.store.current=a.caller.mem.current := by
  obtain ⟨_,_,before,_,tid,raw,out,m,v,file,_,cur,inc,_,_,_,_,data,back,actual⟩ := p
  obtain ⟨_,stores,_⟩ := actual.writes r.scratch (ReadFile.Across.of_data inc cur data back)
  exact (currentOfKept stores).trans (back.current.trans (data.current.trans
    (inc.current.trans (currentOfKept (ReadRequest.frame a.caller a.buf)))))

theorem RefillState.afterStep {c above initial inode pages body n m a o rs}
    (here : RefillState c above initial inode pages body m)
    (h : HeaderRoom c above) (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (step : Fread.RefillStep c n m a o rs)
    (bound : n.toNat≤(Fread.size c).toNat) :
    (n+word o.values 0).toNat≤(Fread.size c).toNat ∧ RefillState c above initial inode pages body o.store := by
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
  have fileAfter := step.result.stream step.ready (child.file ▸ live.file) (.inl rfl) extra
  have after := step.result.memory step.ready
  obtain ⟨pos,low,off⟩ := live.position
  have src := off.sourceFields live.image fd
  obtain ⟨fetched,_,le,delivered,new⟩ := off.afterRead fd step.result step.ready
  rw [src.2.2.1] at le
  have k := live.toRefillKernel.afterRead step.result step.ready (fun r hr => (writable r hr).1)
  have remainder : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  have end_ := (Fread.size c).isLt
  have amount := Nat.min_le_right fetched (word a.caller.args 2).toNat
  rw [←delivered,remainder] at amount
  constructor
  · rw [BitVec.toNat_add_of_lt (by omega)]; omega
  · apply live.move k after.1 (child.file ▸ fileAfter) (step.result.noTimer step.ready) ⟨pos+fetched,by omega,new⟩ (readCurrent step.result step.ready)
    unfold Musl.errnoSlot
    rw [after.2 (word c.args 53) 64 live.tls.fsRead.1 (fun r hr => fsEq ▸ (writable r hr).2)]

/-- The loop invariant and count bound after every accepted sequence of
regular reads, including partial vector copies and scalar read-ahead. -/
theorem RefillState.history {c above initial inode pages body n m log}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (past : Fread.History c n m log) :
    n.toNat≤(Fread.size c).toNat ∧ RefillState c above initial inode pages body m := by
  induction past with
  | start copied =>
    exact ⟨by rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..,
      start.buffered h en copied below statics⟩
  | next _ step _ ih => exact RefillState.afterStep ih.2 h whole step ih.1

/-- Refills for all five header sites from their entry memory. -/
theorem RefillState.regular {c above initial inode pages body}
    (start : RefillState c above initial inode pages body c.mem) (h : HeaderRoom c above)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (ret : c.Returnable) (df : c.args[22].get 1=0)
    (size : (Fread.size c).toNat≤28) (inodeFile : Spec.Llama2c.FileIs initial inode (Spec.Llama2c.ckptBytes body))
    (length : body.length=Spec.Llama2c.bodyLen)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.RegularReady c :=
  ⟨en,ret,h.layout,df,start.timer,fun _ _ _ past more =>
    (start.history h whole en below statics past).2.room h more size inodeFile length buffer stack⟩

/-- The block-2 call from its entry observations. Its continuation carries
the same fopen history and the public fread result for every reply sequence. -/
theorem FirstHeader.callsFromState {S : Callees} (plan : Plan S) {before : State} {v m prior w args above}
    (h : FirstHeader (firstCall w args m) above) (cap : 4≤plan.limit)
    (old : before v m prior) (nz : word v 0≠0) (test : RegistersKeptBut [19] v w) (move : Fread1Args w args)
    {initial inode pages body} (start : RefillState (firstCall w args m) above initial inode pages body (firstCall w args m).mem)
    (whole : Writable code (firstCall w args m).mem (Fread.fp (firstCall w args m)) allocationBytes)
    (inodeFile : Spec.Llama2c.FileIs initial inode (Spec.Llama2c.ckptBytes body)) (length : body.length=Spec.Llama2c.bodyLen)
    (below : dataBase+dataLen≤(firstCall w args m).rsp.toNat-2208)
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp (firstCall w args m),allocationBytes))
    (buffer : (Fread.fp (firstCall w args m)).toNat+1264≤AddressSpace.userAddressLimit)
    (stack : (firstCall w args m).rsp.toNat+above≤AddressSpace.userAddressLimit) :
    Calls plan Fread.regularSpec args (firstCall w args m).mem 0x401faf (FirstReadResult before) prior := by
  have reg := start.regular h.room whole (h.room.entry h.one (h.size ▸ (by decide))) h.ret h.df
    (by rw [h.size]; decide) inodeFile length below statics buffer stack
  exact h.calls plan cap old nz test move (fun n k log past lt => reg.iteration n k log past (by rwa [h.size]))


/-! ## Any regular file

The same loop invariant for the tokenizer's file, from `RegularRefillState`. -/

theorem RegularRefillState.afterStep {c above kind initial inode pages bytes n m a o rs}
    (here : RegularRefillState c above kind initial inode pages bytes m)
    (h : RegularFileRoom c above kind) (whole : Writable code c.mem (Fread.fp c) allocationBytes)
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (step : Fread.RefillStep c n m a o rs)
    (bound : n.toNat≤(Fread.size c).toNat) :
    (n+word o.values 0).toNat≤(Fread.size c).toNat ∧ RegularRefillState c above kind initial inode pages bytes o.store := by
  obtain ⟨mode,oriented,v,loop,child⟩ := step.oriented
  have live := here.oriented h oriented child
  have more : n.toNat<(Fread.size c).toNat := by
    apply Nat.lt_of_le_of_ne bound
    intro eq
    have same : Fread.size c=n := BitVec.eq_of_toNat_eq eq.symm
    apply step.ready.input.positive
    rw [child.count,same,BitVec.sub_self]; rfl
  have fsEq := callbackFS loop child
  have fd : a.fd=BitVec.ofNat 32 kind.fd := by
    have eq := step.ready.input.descriptor
    rw [child.file,live.file.descriptor] at eq
    exact eq.symm
  have num : a.fd.toNat=kind.fd := by rw [fd]; rcases h.regular with rfl|rfl <;> rfl
  have buf : a.buf=regularBuf c := by
    have eq := step.ready.input.buffer
    rw [child.file,live.file.buf] at eq; rcases h.regular with rfl|rfl <;> exact eq.symm
  have room := h.callbackAccess child live.view more whole (fsEq ▸ live.tls) (fsEq ▸ tpDest) (fsEq ▸ live.tpFile)
    (fsEq ▸ live.tpErrno) (fsEq ▸ live.errnoFile)
  have writable (r : Range) (hr : r∈ReadFile.footprint a.caller a.buf) := room.1 r (buf ▸ hr)
  have extra : ReadFile.ScratchApart a.caller a.buf := buf ▸ room.2
  have fileAfter := step.result.stream step.ready (child.file ▸ live.file) h.regular extra
  have after := step.result.memory step.ready
  obtain ⟨pos,low,off⟩ := live.position
  have src := off.sourceFields live.image num
  obtain ⟨fetched,_,le,delivered,new⟩ := off.afterRead num step.result step.ready
  rw [src.2.2.1] at le
  have k := live.toRefillKernel.afterRead step.result step.ready (fun r hr => (writable r hr).1)
  have remainder : (word a.caller.args 2).toNat=(Fread.size c).toNat-n.toNat :=
    child.count ▸ BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound)
  have end_ := (Fread.size c).isLt
  have amount := Nat.min_le_right fetched (word a.caller.args 2).toNat
  rw [←delivered,remainder] at amount
  constructor
  · rw [BitVec.toNat_add_of_lt (by omega)]; omega
  · apply live.move k after.1 (child.file ▸ fileAfter) (step.result.noTimer step.ready) ⟨pos+fetched,by omega,new⟩ (readCurrent step.result step.ready)
    unfold Musl.errnoSlot
    rw [after.2 (word c.args 53) 64 live.tls.fsRead.1 (fun r hr => fsEq ▸ (writable r hr).2)]

/-- The loop invariant and count bound after every accepted sequence of
regular reads, including partial vector copies and scalar read-ahead. -/
theorem RegularRefillState.history {c above kind initial inode pages bytes n m log}
    (start : RegularRefillState c above kind initial inode pages bytes c.mem) (h : RegularFileRoom c above kind)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (past : Fread.History c n m log) :
    n.toNat≤(Fread.size c).toNat ∧ RegularRefillState c above kind initial inode pages bytes m := by
  induction past with
  | start copied =>
    exact ⟨by rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..,
      start.buffered h en copied below dataDest tpDest statics⟩
  | next _ step _ ih => exact RegularRefillState.afterStep ih.2 h whole tpDest step ih.1

/-- Refills for all five header sites from their entry memory. -/
theorem RegularRefillState.regular {c above kind initial inode pages bytes}
    (start : RegularRefillState c above kind initial inode pages bytes c.mem) (h : RegularFileRoom c above kind)
    (whole : Writable code c.mem (Fread.fp c) allocationBytes) (en : Fread.Entry c)
    (ret : c.Returnable) (df : c.args[22].get 1=0)
    (size : (Fread.size c).toNat≤28) (inodeFile : Spec.Llama2c.FileIs initial inode bytes)
    (cap : bytes.length+1051≤LinuxUser.Syscalls.Files.maxFileOffset)
    (below : dataBase+dataLen≤c.rsp.toNat-2208)
    (dataDest : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.dst c,(Fread.size c).toNat))
    (tpDest : NumDisjoint (word c.args 53,8) (Fread.dst c,(Fread.size c).toNat))
    (statics : NumDisjoint (BitVec.ofNat 64 dataBase,dataLen) (Fread.fp c,allocationBytes))
    (buffer : (Fread.fp c).toNat+1264≤AddressSpace.userAddressLimit)
    (dstLimit : (Fread.dst c).toNat+(Fread.size c).toNat≤AddressSpace.userAddressLimit)
    (stack : c.rsp.toNat+above≤AddressSpace.userAddressLimit) : Fread.RegularReady c :=
  ⟨en,ret,h.layout,df,start.timer,fun _ _ _ past more =>
    (start.history h whole en below dataDest tpDest statics past).2.room h more size inodeFile cap tpDest dstLimit buffer stack⟩

end ProvableZdr.Llama2c.ReadCheckpoint
