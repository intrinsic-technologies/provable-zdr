import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites.Call
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites.Origin
import ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites.Memory
import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Advance
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointDiagnosticTypes

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck Mallocng.ScratchDepth.Interior ConfigSites

set_option maxRecDepth 18000
set_option maxHeartbeats 1400000

abbrev stopPin := Either (headerEntry .magic) (diagnostic 25)

theorem fopenControl {l ds0 H0 ds x t a}
    (entry : AtThread l ds0 H0 .start ds x t)
    (enter : Thread.enterFn image "fopen" a x.machine.external (frames 1 0x401f8c []) = some t) : ctrl a := by
  have run := entry.running
  have control := entry.control
  rw [Thread.enterFn_of_func Fopen.lookup] at enter
  cases enter
  have h := ((running_relation entry.agrees run).boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture] at control
  exact (congrArg (fun val : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (val.get 32)) h).trans control

private theorem walk1 {v m u}
    (step : (block 1 (Fn.read_checkpoint.b1 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 1 (Fn.read_checkpoint.b1 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b1) (by decide +kernel) step

private theorem walk2 {v m u}
    (step : (block 2 (Fn.read_checkpoint.b2 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 2 (Fn.read_checkpoint.b2 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b2) (by decide +kernel) step

private theorem ctrl25 {l : Launch} {x : State image} {v k}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) v k [])) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.read_checkpoint.live 25); decide +kernel)).2.symm

theorem nullBranch {l ds0 H0 a v ds x t q y o rs} (rules : LocalRules)
    (atX : AtThread l ds0 H0 .start ds x t) (ctx : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v) (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (shape : layout l ds0 v x.machine.external) (ctrlV : ctrl v)
    (hit : Returned l ds0 H0 a q y o rs) (zero : word o.values 0 = 0) :
    ∃ w, (b1 o).blockStep image = .next (block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) w o.store []) ∧
      AtPrefixVM l q q y (b1 o) ∧
      ∀ {now z m}, AtPrefixVM l q now z (block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) w m []) →
        TimersExpired o.store m →
        AtThread l ds0 H0 .failedOpen now z (block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) w m []) ∧
        ReaderBlockEntry l ds0 w ∧ w[22].get 1 = 0 ∧
        word w 5 = reg (atPrefix l ds0) .rdi ∧ ReaderExtra l ds0 z.machine.external := by
  have argsEq := pre.1.1
  subst v
  obtain ⟨w,step,test⟩ := fopenNull o.values o.store [] zero
  have fr := hit.failed zero
  refine ⟨w,step,prefixStart fr hit.agrees hit.running hit.only,?_⟩
  intro now z m reach time
  have ⟨pref,ex,same,noEntry,ag,run,only,ph,pipe,kern⟩ := reach
  have mem : m = z.machine.external := (running_relation ag run).store
  have store : o.store = y.machine.external := (running_relation hit.agrees hit.running).store
  have next := frameAfterWalk rules fr hit.running hit.agrees rfl reach (k:=m) rfl (KeptBytes.refl o.store []) time
    (by intro r h; cases h)
  have path := rules.ofKeptBytesExtra l fr hit.path (KeptBytes.refl y.machine.external [])
    (by intro r h; cases h) (store ▸ mem ▸ time) pref ex same noEntry ⟨ph,pipe⟩ kern
  obtain ⟨caller,geo⟩ := callerGeometry atX.frame ctx
  have words := (failedWords hit.post.2.2 zero caller geo).shutdownReads
    (pre.1.2 ▸ atX.reads) (pre.1.2 ▸ atX.tidWord)
  obtain ⟨_,bp,_,_,_,_,saved⟩ := hit.post.1.2.2
  have h {i} (hi : i < Reg.count) (clean : i ∉ [19]) := test.get i hi clean
  have pathReg : word w 5 = reg (atPrefix l ds0) .rdi :=
    (congrArg (Value.get 64) (h (i:=5) (by decide) (by decide))).trans (bp.trans (shape.1))
  refine ⟨?_,?_,?_,pathReg,path⟩
  · refine ⟨next,ag,run,only,?_,mem ▸ exitReadsAfterTimers words.1 time,mem ▸ ?_⟩
    · rw [ctrl25 ag run,h (i:=39) (by decide) (by decide)]
      exact (congrArg Prod.snd saved).trans (ctrlV)
    · exact (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 _ _).trans words.2
  · constructor
    · have sp := hit.post.1.2.1
      have e : a.caller.rsp = readerSp l ds0 - 96 := regs.rsp
      rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (h (i:=4) (by decide) (by decide)),sp,e]
      bv_omega
    · exact (congrArg (Value.get 64) (h (i:=53) (by decide) (by decide))).trans ((congrArg Prod.fst saved).trans (regs.fs))
  · exact (congrArg (Value.get 1) (h (i:=22) (by decide) (by decide))).trans hit.post.2.1

theorem nullSites {l ds0 H0 a v ds x t q y o rs} (rules : LocalRules)
    (atX : AtThread l ds0 H0 .start ds x t) (ctx : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v) (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (shape : layout l ds0 v x.machine.external) (ctrlV : ctrl v)
    (hit : Returned l ds0 H0 a q y o rs) (zero : word o.values 0 = 0) : Next l q stopPin := by
  obtain ⟨w,step,start,handoff⟩ := nullBranch rules atX ctx regs pre shape ctrlV hit zero
  let mk := fun m => block 25 (Fn.read_checkpoint.b25 place_read_checkpoint) w m []
  intro tail
  apply walkSites (stop:=stopPin) mk (fun _ => rfl) (fun _ _ _ _ _ => rfl) _ tail start (walk1 step) (.refl _)
  intro now z m reach time
  obtain ⟨atZ,blockRegs,df,path,extra⟩ := handoff reach time
  have mem : m = z.machine.external := (running_relation atZ.agrees atZ.running).store
  exact .inr ⟨ds0,H0,.failedOpen,w,m,_,z,.fopen path (mem ▸ pathAt_iff_extra.mpr extra),
    atZ,blockRegs.rsp,blockRegs.fs,df⟩

private theorem retimeResult {l} {p : FileMalloc l} {n o rs k} (result : p.openResult n o rs)
    (time : TimersExpired o.store k) : p.openResult n {o with store := k} rs := by
  refine ⟨result.log,result.initialized,result.same,fun nz => timesTrans (result.times nz) time,
    result.post.1,result.post.2.1,?_⟩
  cases result.post.2.2 with
  | denied r e ax s z f errno exp => exact .denied r e ax s z f errno (timesTrans exp time)
  | opened r s ch fd nz same exp => exact .opened r s ch fd nz same (timesTrans exp time)
  | failed r s ch fd z close zero exp => exact .failed r s ch fd z close zero (timesTrans exp time)

private theorem magic {l} {p : FileMalloc l} {pages n o rs w args} (origin : FileOrigin p pages)
    (result : p.openResult n o rs) (nz : word o.values 0 ≠ 0)
    (test : RegistersKeptBut [19] o.values w) (move : Fread1Args w args) :
    let d := firstCall w args o.store
    LocalWord 20 d ∧ TimerItem d 488 l.initial l.ports.model pages l.body 0 ∧
      ConfigRoom d (word args 12) 488 ∧ Writable code d.mem 0x417324 4 := by
  obtain ⟨file,_,alloc⟩ := checkpointOpenedAllocation p.heap result.initialized result.same nz (result.times nz)
  have kind : (p.a.wrap p.inner).kind = .checkpoint := by simp [Fopen.Context.kind,p.header]
  rw [kind] at file
  have geom := origin.openFrame result nz
  obtain ⟨local_,item⟩ := geom.toMagicFrame.firstItem l.ok.files l.ok.bodyOk file alloc result.post.2.1 test move
  exact ⟨local_,item,geom.config (show First o (firstCall w args o.store) from ⟨w,test,move,rfl⟩)⟩

theorem successBranch {l ds0 H0 a v ds x t q y o rs} (rules : LocalRules)
    (atX : AtThread l ds0 H0 .start ds x t) (ctx : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v) (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (shape : layout l ds0 v x.machine.external) (src : sourceAt l ds0 x.machine) (ctrlV : ctrl v)
    (hit : Returned l ds0 H0 a q y o rs) (nz : word o.values 0 ≠ 0) : ∃ w args,
    (b1 o).blockStep image = .next (block 2 (Fn.read_checkpoint.b2 place_read_checkpoint) w o.store []) ∧
    (block 2 (Fn.read_checkpoint.b2 place_read_checkpoint) w o.store []).blockStep image =
      .next (readThread 3 0x401faf args (firstCall w args o.store).mem) ∧
    AtPrefixVM l q q y (b1 o) ∧
    ∀ {now z m}, AtPrefixVM l q now z (readThread 3 0x401faf args m) →
      TimersExpired (firstCall w args o.store).mem m →
      headerEntryAt .magic l now z (readThread 3 0x401faf args m) := by
  have argsEq := pre.1.1
  subst v
  obtain ⟨p,n,events,rfl,res,owner,apart,sent,frame⟩ := hit.opened nz
  obtain ⟨pages,origin,close⟩ := originAtReturn frame ctx
  obtain ⟨caller,geo⟩ := callerGeometry frame ctx
  obtain ⟨w,branch,test⟩ := fopenOk o.values o.store [] nz
  have geom := origin.openFrame res nz
  have slotEq : slot w = slot o.values :=
    congrArg (fun z : Value => z.get 64 - 8) (test.get 4 (by decide) (by decide))
  have wr : Writable code o.store (slot w) 8 := by
    rw [slotEq]; exact geom.locals.sub (Nat.le_refl _) (by omega)
  obtain ⟨args,call,move⟩ := fread1Call w o.store [] wr
  rw [enterRead] at call
  refine ⟨w,args,branch,call,prefixStart frame hit.agrees hit.running hit.only,?_⟩
  intro now z m reach time
  obtain ⟨k,elapsed,rfl⟩ := pushRetime time
  let out := {o with store := k}
  let d := firstCall w args k
  have res' : p.openResult n out events := retimeResult res elapsed
  have first : First out d := ⟨w,test,move,rfl⟩
  obtain ⟨local_,item,cfg,gs⟩ := magic origin res' nz test move
  have ⟨pref,ex,same,noEntry,ag,run,only,safe,pipe,kern⟩ := reach
  have store : o.store = y.machine.external := (running_relation hit.agrees hit.running).store
  have mem : d.mem = z.machine.external := (running_relation ag run).store
  have slotOld : slot o.values = p.a.caller.rsp := by unfold slot; rw [hit.post.1.2.1]; bv_omega
  have sp : p.a.caller.rsp = readerSp l ds0 - 96 := regs.rsp
  have sv := slotEq.trans (slotOld.trans sp)
  have slotD : d.rsp = slot w := move.2.2.2.2.2.1
  have fp : Fread.fp d = word o.values 0 :=
    move.2.2.2.1.trans (congrArg (Value.get 64) (test.get 0 (by decide) (by decide)))
  have push := KeptBytes.store o.store (slot w) (0x401faf : Ptr)
  have bound (depth : Nat) (bot : 96 ≤ depth) (hi : depth ≤ 4096) :
      ∀ r ∈ [(slot w,8)], InDest (readerSp l ds0) r.1 r.2 depth := by
    intro r h; obtain rfl := List.mem_singleton.mp h
    apply Or.inl
    change (readerSp l ds0 - BitVec.ofNat 64 depth).toNat ≤ (slot w).toNat ∧
      (slot w).toNat+8 ≤ (readerSp l ds0-BitVec.ofNat 64 48).toNat
    rw [sv]; have floor := frame.statics.floor
    change _ ≤ (readerSp l ds0 - BitVec.ofNat 64 96).toNat ∧ (readerSp l ds0 - BitVec.ofNat 64 96).toNat + 8 ≤ _
    rw [rsp_sub_toNat (by omega),rsp_sub_toNat (by omega),rsp_sub_toNat (by omega)]; omega
  have next := frameAfterWalk rules frame hit.running hit.agrees rfl reach rfl push time (bound 4096 (by decide) (by decide))
  have physPush : KeptBytes y.machine.external (memStore o.store (slot w) (0x401faf : Ptr)) [(slot w,8)] := by rw [←store]; exact push
  have extra := rules.ofKeptBytesExtra l frame hit.path physPush (bound 4096 (by decide) (by decide))
    (mem ▸ time) pref ex same noEntry ⟨safe,pipe⟩ kern
  have sent' := rules.ofKeptBytesSentinels l frame sent physPush (bound 96 (by decide) (by decide))
    (mem ▸ time) pref ex same noEntry ⟨safe,pipe⟩ kern
  have keep : (p.a.caller.rsp,488) ∈ p.a.keep := by
    obtain ⟨_,_,h⟩ := ctx
    rw [h]; apply List.mem_cons_of_mem
    unfold openKeep
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have words := successWords origin caller geo keep res' nz
  have shape' : layout l ds0 p.a.caller.args p.a.caller.mem := pre.1.2 ▸ shape
  have gr := origin.openFrame res' nz
  have win : Window k (slot w) 2208 488 := slotEq ▸ gr.window
  have floor : 0x419000 ≤ (slot w).toNat-2208 := slotEq ▸ gr.layout.stackBase
  have pushed : KeptBytes k d.mem [(slot w,8)] := KeptBytes.store ..
  have high := win.high
  have exit := (words.exit.trans (ExitMemoryFrame.stack win.injective pushed (by
    intro r h; obtain rfl := List.mem_singleton.mp h
    change 0x4180ac ≤ (slot w).toNat ∧ (slot w).toNat + 8 ≤ Memory.userLimit
    omega))).shutdownReads (pre.1.2 ▸ atX.reads) (pre.1.2 ▸ atX.tidWord)
  have spill : memLoad d.mem ((readerSp l ds0-96)+16) 64 = readerSp l ds0+136 := by
    have addr : (slot w + 16).toNat = (slot w).toNat+16 := toNat_add_ofNat high (by decide : 16<488)
    rw [←sv]
    apply Eq.trans (pushed.load_disj win.injective (by rw [addr]; omega) (by
      intro r member; obtain rfl := List.mem_singleton.mp member
      refine ⟨by change (slot w).toNat+8 ≤ _; omega,.inr ?_⟩
      change (slot w).toNat+8 ≤ (slot w+16).toNat; omega))
    rw [slotEq,slotOld,words.spill,sp]; exact shape'.2.2.2.2.2.2.2.1
  have held (j : Nat) (hj : j < Reg.count) (h1 : j ∉ [19]) (h2 : j ∉ [1,2,3,4,6,7]) :=
    (move.2.2.2.2.2.2.get j hj h2).trans (test.get j hj h1)
  have wd (j : Nat) (hj : j < Reg.count) (h1 : j ∉ [19]) (h2 : j ∉ [1,2,3,4,6,7]) :=
    congrArg (Value.get 64) (held j hj h1 h2)
  obtain ⟨_,bp,r12,r13,r14,r15,saved⟩ := hit.post.1.2.2
  obtain ⟨oldBp,old12,old13,old14,old15,_,_,_⟩ := shape
  have fs := (wd 53 (by decide) (by decide) (by decide)).trans ((congrArg Prod.fst saved).trans (regs.fs))
  have ret : d.ret = 0x401faf := by
    change memLoad (memStore k (slot w) _) d.rsp 64 = _
    rw [slotD]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (by rw [show slot w = slot out.values from slotEq]; exact gr.locals.sub (Nat.le_refl _) (by omega))
  refine ⟨ds0,H0,p,pages,n,out,events,d,d,?_,ctx,origin,close.closeSite,owner,close,apart,res',nz,first,
    .start,item,mem,ret,⟨slotD.trans sv,fs⟩,enterRead ..,?_,mem ▸ pathAt_iff_extra.mpr extra,gs,?_,local_,cfg⟩
  · refine ⟨fp ▸ next,ag,run,only,?_,mem ▸ exit.1,mem ▸ exit.2⟩
    rw [readCtrl ag run,held 39 (by decide) (by decide) (by decide)]
    exact (congrArg Prod.snd saved).trans (ctrlV)
  · refine ⟨?_,?_,?_,?_,?_,fs,?_,spill,mem ▸ sentinels_iff.mpr sent'⟩
    · exact (wd 5 (by decide) (by decide) (by decide)).trans (bp.trans (oldBp))
    · exact (wd 12 (by decide) (by decide) (by decide)).trans (r12.trans (old12))
    · exact (wd 13 (by decide) (by decide) (by decide)).trans (r13.trans (old13))
    · exact (wd 14 (by decide) (by decide) (by decide)).trans (r14.trans (old14))
    · exact (wd 15 (by decide) (by decide) (by decide)).trans (r15.trans (old15))
    · exact (congrArg (Value.get 1) (held 22 (by decide) (by decide) (by decide))).trans hit.post.2.1
  · have pipes : z.machine.external.pipes = x.machine.external.pipes := by
      rw [←mem,pre.1.2]
      obtain ⟨_,eqn⟩ := pushed.eq
      rw [eqn]; exact words.pipes
    exact Eq.trans (by unfold Spec.Llama2c.pipeBytes KernelData.pipe?; rw [pipes]) src

theorem successSites {l ds0 H0 a v ds x t q y o rs} (rules : LocalRules)
    (atX : AtThread l ds0 H0 .start ds x t) (ctx : ReaderFopenContext l ds0 H0 a)
    (regs : ReaderCallEntry l ds0 v) (pre : (Fopen.timerSpec l.tid).pre a v x.machine.external)
    (shape : layout l ds0 v x.machine.external) (src : sourceAt l ds0 x.machine) (ctrlV : ctrl v)
    (hit : Returned l ds0 H0 a q y o rs) (nz : word o.values 0 ≠ 0) : Next l q stopPin := by
  obtain ⟨w,args,branch,call,start,handoff⟩ := successBranch rules atX ctx regs pre shape src ctrlV hit nz
  intro tail
  exact walkSites (stop:=stopPin) (readThread 3 0x401faf args) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) (fun reach time => .inl ⟨_,_,handoff reach time⟩)
    tail start ((walk1 branch).trans (walk2 call)) (.refl _)

end ProvableZdr.Llama2c.Parts.Checkpoint.FopenSites
