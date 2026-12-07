import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Return

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointClosure ConfigSites

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev fdStore (o : Fdopen.Out) := memStore o.store (word o.values 15) ((word o.values 0).setWidth 32)

theorem mapHandoff {l ds0 H0 c ds x o rs now y w args dest z m}
    (rules : LocalRules) (h : OpenAt l ds0 H0 c ds x)
    (r : ReturnedAt (c:=c) (l:=l) (ds0:=ds0) (H0:=H0) o rs now y)
    (ok : (word o.values 0).setWidth 32 ≠ 0xffffffff)
    (r8 : word w 8 = ((word o.values 0).setWidth 32).setWidth 64)
    (keep : RegistersKeptBut [8,19] o.values w) (move : MmapArgs w (fdStore o) args)
    (vm : AtPrefixVM l now dest z (mmapThread args m))
    (time : TimersExpired (memStore (fdStore o) (slot w) (0x4020b6 : Ptr)) m) :
    mmapEntryAt l dest z (mmapThread args m) := by
  have ret := h.returned r.post
  have good := (ret.fd.resolve_left (fun bad => ok (bad ▸ rfl))).1
  have fd := h.fd r
  have stack : slot w = c.rsp := by
    unfold slot; rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (keep.get 4 (by decide) (by decide)),ret.rsp]; bv_omega
  obtain ⟨fr,sent⟩ := r.ok good
  have high := h.raw.frame.window.high
  have base : c.rsp = readerSp l ds0 - 96 := h.regs.rsp
  have stored : o.store = y.machine.external := (running_relation r.agrees r.run).store
  have write := KeptBytes.store o.store (word o.values 15) ((word o.values 0).setWidth 32)
  have push := KeptBytes.store (fdStore o) (slot w) (0x4020b6 : Ptr)
  have bytes := write.trans push
  have within (d : Nat) (lo : 96 ≤ d) (hi : d ≤ 4096) :
      ∀ q ∈ [(word o.values 15,4),(slot w,8)], InDest (readerSp l ds0) q.1 q.2 d := by
    intro q hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fdBounds base high fd d
    · obtain rfl := List.mem_singleton.mp hr
      exact slotBounds (stack.trans base) fr.statics.floor lo hi
  have next := frameAfterWalk rules fr r.run r.agrees rfl vm rfl bytes time (within 4096 (by decide) (by decide))
  obtain ⟨pref,ex,atz,out,ag,run,only,safe,pipe,ker⟩ := vm
  have mem : m = z.machine.external := (running_relation ag run).store
  have sent' := rules.ofKeptBytesSentinels l fr sent (stored ▸ bytes) (within 96 (by decide) (by decide))
    (mem ▸ time) pref ex atz out ⟨safe,pipe⟩ ker
  have retimed := timerView (p:=c.rsp) time
  have inj := AllInjective.of_space ret.space h.raw.frame.window.injective
  have fdNat := (congrArg BitVec.toNat fd).trans (h.raw.frame.addr (i:=464) (by decide))
  have final := ((returnView h ret).trans (storeView bytes inj h.low high (by
    intro q hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .inr ⟨fdNat,rfl⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact .inl ⟨congrArg BitVec.toNat stack,rfl⟩))).trans retimed
  have shut := final.shutdown (h.mem.symm ▸ h.actual.reads) (h.mem.symm ▸ h.actual.tidWord)
  have saved (i : Fin Reg.count) (hi : i ∈ Musl.calleeSaved) : args[i] = c.args[i] := by
    apply Eq.trans (move.2.2.2.2.2.2.2.get i.val i.isLt ?_) ((keep.get i.val i.isLt ?_).trans (ret.saved i hi))
    all_goals revert i; decide
  have picked : word args 4 = c.rsp := move.2.2.2.2.2.2.1.trans stack
  have cfg := (show View c.rsp x.machine.external z.machine.external from mem ▸ h.mem ▸ final).header base high h.header
  have spill := final.stack high 16 64 (by decide) (by decide) (.inl (by decide))
  have length := (final.stack high 480 64 (by decide) (by decide) (.inr ⟨by decide,by decide⟩)).trans h.raw.length
  have fdVal : memLoad m (word o.values 15) 32 = 3 := by
    apply (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 ..).trans
    apply (push.load_disj (AllInjective.of_space write.space inj) (h.raw.fdWrite ret).1 ?_).trans
    · apply Eq.trans (memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (h.raw.fdWrite ret))
      rw [good]; rfl
    · intro q hr; obtain rfl := List.mem_singleton.mp hr
      rw [stack]; exact ⟨by change c.rsp.toNat+8 ≤ _; omega,.inr (by change c.rsp.toNat+8 ≤ (word o.values 15).toNat; omega)⟩
  have fs := (congrArg (Value.get 64) (saved 53 (by decide))).trans h.raw.fs
  have regs : ReaderCallEntry l ds0 args := ⟨picked.trans base,fs⟩
  rw [base] at spill
  have ly := layoutRegs h.layout_ saved (spill.trans h.layout_.2.2.2.2.2.2.2.1) (mem.symm ▸ sent')
  have src : sourceAt l ds0 z.machine := by
    have pipes : z.machine.external.pipes = x.machine.external.pipes := by
      rw [←mem,←h.mem]; exact (timerPipes time).trans ((keptPipes bytes).trans (h.pipes r.post))
    exact Eq.trans (by unfold Llama2c.pipeBytes KernelData.pipe?; rw [pipes]) h.source
  have atZ : AtThread l ds0 H0 .reopened dest z (mmapThread args m) := by
    refine ⟨next,ag,run,only,?_,mem ▸ shut.1,mem ▸ shut.2⟩
    rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
    have eqn := ((running_relation ag run).boundary.at_knows 39 39
      (by change (39,39) ∈ entryMap (Fn.__mmap.live 0); decide +kernel)).2
    exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32))
      (eqn.symm.trans (saved 39 (by decide)))).trans h.ctrl
  -- Move the expiries back across both stores before constructing the
  -- activation. This selects the actual descriptor table at the call.
  obtain ⟨mid,tMid,hm⟩ := pushRetime time
  obtain ⟨k,elapsed,hm'⟩ := storeRetime tMid
  let o' := {o with store := k}
  have post' : openSpec.post (c.args,c.mem) o' rs := by
    obtain ⟨n,post,t,eqn⟩ := r.post
    exact ⟨n,post,timesTrans t elapsed,congrArg (fun v : Fdopen.Out => {v with store:=k}) eqn⟩
  have same : MmapArgs w mid args := by
    obtain ⟨a,b,rest⟩ := move
    exact ⟨a,b.trans (Musl.memLoad_of_memory tMid.memory.1 tMid.memory.2.1 ..).symm,rest⟩
  have midEq : mid = fdStore o' := hm'
  obtain ⟨_,wr,ready⟩ := h.raw.mapReady (h.returned post') h.raw.tree ok r8 keep
  obtain ⟨a,caller,map⟩ := ready args (by rw [midEq] at same; exact same)
  have caller' : a.caller = ⟨args,m⟩ := by rw [caller,hm,midEq]
  have pc : a.caller.ret = 0x4020b6 := by
    rw [caller]
    change memLoad (memStore (fdStore o') (slot w) _) (word args 4) 64 = _
    rw [move.2.2.2.2.2.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
  refine ⟨ds0,H0,c,a,atZ,map,?_,pc,?_,?_,?_,cfg,?_,?_,src⟩ <;> rw [caller']
  · exact mem
  · exact regs
  · exact ly
  · exact enterMap ..
  · rw [fd,base] at fdVal
    rwa [show readerSp l ds0-96+464 = readerSp l ds0+368 by bv_omega] at fdVal
  · change memLoad m (c.rsp+480) 64 = _ at length
    rw [base,show readerSp l ds0-96+480 = readerSp l ds0+384 by bv_omega] at length
    exact length

end ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites
