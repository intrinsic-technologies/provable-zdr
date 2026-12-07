import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Stages
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSingleton

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev finalPin := Either (headerEntry .classifier) (diagnostic 24)

theorem prefixStart {l ds0 H ph now y t}
    (fr : ReaderFrame l ds0 H ph now y.machine) (ag : Agrees instrs.lifting y)
    (run : Running y l.tid t) (only : OnlyTask y.machine l.tid) : AtPrefixVM l now now y t :=
  ⟨List.prefix_refl _,fr.ex,fr.at_,fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim,
    ag,run,only,fr.physical.1,fr.physical.2,fr.kernel⟩

theorem ctrlAt24 {l : Launch} {x : State image} {v k}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) v k [])) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.read_checkpoint.live 24); decide +kernel)).2.symm

section
variable {l ds0 H0 p pages first} {a : Anchor l ds0 H0 p pages first}
    {b pos pc c ds x} (e : Entry a b pos pc c ds x) (rules : LocalRules)
    {now y o rs body} (post : Fread.Timer.regularSpec.post c o rs)
    (fr : ReaderFrame l ds0 H0 (.fileOpen (Fread.fp c) p.J) now y.machine)
    (ag : Agrees instrs.lifting y) (run : Running y l.tid (block b body o.values o.store []))
    (only : OnlyTask y.machine l.tid) (above : c.rsp.toNat+24 ≤ (Fread.dst c).toNat)

include e rules post fr ag run only above in
theorem short {w} (bad : word o.values 0 ≠ 1) (keep : RegistersKeptBut [19] o.values w)
    (walk : ReaderWalk (block b body o.values o.store []) (block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) w o.store [])) :
    Next l now finalPin := by
  let mk := fun m => block 24 (Fn.read_checkpoint.b24 place_read_checkpoint) w m []
  apply fun tail => walkSites (stop:=finalPin) mk (fun _ => rfl) (fun _ _ _ _ _ => rfl) ?_ tail
    (prefixStart fr ag run only) walk (.refl _)
  intro dest z m atVM time
  let o' := {o with store := m}
  have post' : Fread.Timer.regularSpec.post c o' rs := retimePost post time
  have memory := memoryAfter e.actual.frame a.context e.item e.mem e.regs above e.memory post'
    (KeptBytes.refl m [(c.rsp,8)])
  have next := frameAfterWalk rules fr run ag rfl atVM (k:=m) rfl (KeptBytes.refl o.store []) time
    (by intro q member; cases member)
  obtain ⟨_,_,_,_,ag',run',only',_⟩ := atVM
  have eqn : m = z.machine.external := (running_relation ag' run').store
  obtain ⟨abi,df⟩ := TimerItem.returnedABI post
  obtain ⟨_,_,_,_,_,_,saved⟩ := abi.2.2
  have wd := fun (i : Nat) (hi : i < Reg.count) (clean : i ∉ [19]) => keep.get i hi clean
  have empty : ExitFile.consumed m (Fread.fp c) := e.item.shortConsumed (o:=o') post' bad
  apply Or.inr
  refine ⟨ds0,H0,.fileOpen (Fread.fp c) p.J,w,m,Fn.read_checkpoint.b24 place_read_checkpoint,z,
    ErrorEdge.short empty,?_,?_,?_,?_⟩
  · refine ⟨next,ag',run',only',?_,eqn ▸ memory.shutdown,eqn ▸ memory.tid⟩
    rw [ctrlAt24 ag' run',wd 39 (by decide) (by decide)]
    exact (congrArg Prod.snd saved).trans e.control
  · change word w 4 = _
    rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (wd 4 (by decide) (by decide)),abi.2.1,
      show c.rsp = _ from e.regs.rsp]
    bv_omega
  · exact (congrArg (Value.get 64) (wd 53 (by decide) (by decide))).trans ((congrArg Prod.fst saved).trans e.regs.fs)
  · exact (congrArg (Value.get 1) (wd 22 (by decide) (by decide))).trans df

include e rules post fr ag run only above in
theorem advance {w i bi bj addr n nextPos newPC args} {T : Call → Prop} (one : word o.values 0 = 1)
    (site : HeaderCall w i bi bj newPC addr n)
    (order : HeaderOrder pos nextPos newPC)
    (regs : HeaderRegs o.values w) (kept : RegistersKeptBut [2,19] o.values w)
    (move : FreadArgs addr (BitVec.ofNat 64 n) w args)
    (walk : ReaderWalk (block b body o.values o.store [])
      (readThread (i+1) newPC args (memStore o.store (slot w) newPC)))
    (admits : ∀ m, Fread.Timer.regularSpec.post c {o with store:=m} rs →
      let d := laterCall newPC w args m
      d.ret = newPC ∧ TimerItem d 488 l.initial l.ports.model pages l.body nextPos ∧ T d)
    (cont : ∀ {dest z d}, Entry a (i+1) nextPos newPC d dest z → T d → Next l dest finalPin) :
    Next l now finalPin := by
  let mid : Pin := fun _ dest => ∃ z d, Entry a (i+1) nextPos newPC d dest z ∧ T d
  apply bind (mid:=mid) _ (by rintro q ⟨z,d,en,h⟩; exact cont en h)
  apply fun tail => walkSites (stop:=mid) (readThread (i+1) newPC args) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) ?_ tail (prefixStart fr ag run only) walk (.refl _)
  intro dest z m atVM time
  obtain ⟨k,elapsed,eqn⟩ := pushRetime time
  subst m
  let o' := {o with store:=k}
  let d := laterCall newPC w args k
  have post' := retimePost post elapsed
  obtain ⟨ret,item,hT⟩ := admits k post'
  have pushed : HeaderPush o' d newPC := ⟨w,i,bi,bj,addr,n,site,regs,kept,move,rfl⟩
  have dsame := pushed.space e.item post'
  have slotEq := (e.item.returnSlot post regs).1
  have bytes := KeptBytes.store o.store (slot w) newPC
  have next := frameAfterWalk rules fr run ag rfl atVM rfl bytes time (by
    intro r member; obtain rfl := List.mem_singleton.mp member
    apply Or.inl
    change (readerSp l ds0 - BitVec.ofNat 64 4096).toNat ≤ (slot w).toNat ∧ (slot w).toNat + 8 ≤ (readerSp l ds0 - BitVec.ofNat 64 48).toNat
    rw [slotEq,show c.rsp = _ from e.regs.rsp]
    change _ ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat ∧ (readerSp l ds0 - BitVec.ofNat 64 96).toNat + 8 ≤ _
    have floor := fr.statics.floor
    rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]; omega)
  obtain ⟨_,_,_,_,ag',run',only',_⟩ := atVM
  have mem : d.mem = z.machine.external := (running_relation ag' run').store
  have pushedBytes : KeptBytes k d.mem [(c.rsp,8)] := by
    rw [←slotEq]; exact KeptBytes.store ..
  have memAt := memoryAfter e.actual.frame a.context e.item e.mem e.regs above e.memory post'
    pushedBytes
  have hist := e.reads.read e.item post' one order pushed
  have hist' : HeaderReads blank first [] 488 l.initial l.ports.model pages l.body nextPos d [] := by
    have zero (log : List (KernelState × Decision)) : callsObserved blank log = [] := by
      induction log with
      | nil => rfl
      | cons _ _ ih => exact ih
    simpa only [zero,List.append_nil] using hist
  obtain ⟨abi,df⟩ := TimerItem.returnedABI post
  obtain ⟨_,bp,r12,r13,r14,r15,saved⟩ := abi.2.2
  have held (j : Nat) (bound : j < Reg.count) (orig : j ∉ [2,19]) (shuf : j ∉ [1,2,4,6,7]) :=
    (move.2.2.2.2.2.get j bound shuf).trans (kept.get j bound orig)
  have sameWord (j : Nat) (bound : j < Reg.count) (orig : j ∉ [2,19]) (shuf : j ∉ [1,2,4,6,7]) :
      word args j bound = word o.values j bound := congrArg (Value.get 64) (held j bound orig shuf)
  have fs := (sameWord 53 (by decide) (by decide) (by decide)).trans ((congrArg Prod.fst saved).trans e.regs.fs)
  obtain ⟨oldBP,old12,old13,old14,old15,_,_,_⟩ := e.shape
  refine ⟨z,d,⟨⟨dsame.2.2.symm ▸ next,ag',run',only',?_,mem ▸ memAt.shutdown,mem ▸ memAt.tid⟩,
    hist',item,mem,ret,⟨dsame.2.1.trans e.regs.rsp,fs⟩,?_,memAt.path,memAt.groupWrite,?_⟩,hT⟩
  · rw [readCtrl ag' run',held 39 (by decide) (by decide) (by decide)]
    exact (congrArg Prod.snd saved).trans e.control
  · refine ⟨?_,?_,?_,?_,?_,fs,?_,memAt.spill,memAt.sent⟩
    · exact (sameWord 5 (by decide) (by decide) (by decide)).trans (bp.trans oldBP)
    · exact (sameWord 12 (by decide) (by decide) (by decide)).trans (r12.trans old12)
    · exact (sameWord 13 (by decide) (by decide) (by decide)).trans (r13.trans old13)
    · exact (sameWord 14 (by decide) (by decide) (by decide)).trans (r14.trans old14)
    · exact (sameWord 15 (by decide) (by decide) (by decide)).trans (r15.trans old15)
    · exact (congrArg (Value.get 1) (held 22 (by decide) (by decide) (by decide))).trans df
  · have pipes : z.machine.external.pipes = x.machine.external.pipes := by
      rw [←mem,←e.mem]
      obtain ⟨back,eqn⟩ := pushedBytes.eq
      rw [eqn]; exact headerPipes post'
    exact Eq.trans (by unfold Spec.Llama2c.pipeBytes KernelData.pipe?; rw [pipes]) e.source

end
end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
