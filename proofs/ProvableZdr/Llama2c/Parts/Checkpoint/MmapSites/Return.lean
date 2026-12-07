import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Words
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenEntry.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.ReopenSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Call
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Memory
import ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites.Walk
import ProvableZdr.Llama2c.MapWeights.Layout

namespace ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Img Llama2c.Calls Llama2c.ReadCheckpoint FileReader Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointClosure
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck Musl.Stdio
open Mallocng.ScratchDepth.Interior Llama2c.ReadCheckpoint.CheckpointEntryStages

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev Stop := Either weights (diagnostic 27)
abbrev ctrl (v : Regs) := (savedControls v).2
abbrev defaultCtrl := Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80

theorem initialCtrl {l ds0 H0 ds x t v} (start : AtThread l ds0 H0 .reopened ds x t)
    (ent : Thread.enterFn image "__mmap" v x.machine.external (frames 20 0x4020b6 []) = some t) :
    ctrl v = defaultCtrl := by
  have run := start.running
  rw [Thread.enterFn_of_func Musl.Mman.func___mmap] at ent
  cases ent
  have eqn := ((running_relation start.agrees run).boundary.at_knows 39 39
    (by change (39,39) ∈ entryMap (Fn.__mmap.live 0); decide +kernel)).2
  have h := start.control
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture] at h
  exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32)) eqn).trans h

structure Input (l : Launch) (ds0 : List Decision) (c : Call) (a : Mmap.MmapFile.Activation) (x : KernelState) : Prop where
  map : MapEntry l c a
  mem : a.caller.mem = x.external
  regs : ReaderCallEntry l ds0 a.caller.args
  layout_ : layout l ds0 a.caller.args a.caller.mem
  header : parsedHeader l ds0 x
  fd : memLoad a.caller.mem (readerSp l ds0+368) 32 = 3
  length : memLoad a.caller.mem (readerSp l ds0+384) 64 = BitVec.ofNat 64 Llama2c.ckptLen
  source : sourceAt l ds0 x
  mx : ctrl a.caller.args = defaultCtrl
  foreign : Mallocng.RangesMapped a.caller.mem (heapEnv l).foreign
  tree : a.caller.mem.fileSystem = l.initial.external.fileSystem
  reads : ExitReads x.external
  tid : memLoad x.external 0x4180a8 32 = BitVec.ofNat 32 l.tid.val

private theorem mmapPipes {a o rs} (post : mmapSpec.post a o rs) : o.store.pipes = a.caller.mem.pipes := by
  obtain ⟨_,s,_,_,k,_,_,before,_,effect,_,_,_,after_,_⟩ := timerPost post
  have same {a b tid w} (f : Musl.CallsKeptApart a b tid id w) : b.pipes = a.pipes := by
    obtain ⟨⟨_,_,_,_,t,eqn⟩,_⟩ := f
    rw [eqn]; exact (ReopenSites.timerPipes t).trans rfl
  obtain ⟨t,_,_,_,d,choice,_,_,rfl⟩ := effect
  exact (same after_).trans ((congrArg KernelData.pipes (ReadCheckpoint.Mmap.chosen_keep d t.space choice)).trans (same before))

def Handoff (l : Launch) (q : List Decision) (o : Fdopen.Out) : Prop :=
  ∃ (n : Nat) (last : Thread KernelData) (k : KernelData), n ≤ 128 ∧
    ReopenEntry.CountedWalk n (TestThread o) (last.withStore k) ∧
    ((∀ {ds z m}, AtPrefixVM l q ds z (last.withStore m) → TimersExpired k m →
      Here Concrete.carry l .weights z.machine ∧ weights l ds) ∨
     (n ≤ 3 ∧ ∀ {ds z m}, AtPrefixVM l q ds z (last.withStore m) → TimersExpired k m →
      diagnosticAt 27 l ds z (last.withStore m) ∧ diagnostic 27 l ds))

theorem readerReturn {l ds0 c a entryState H0 q o rs y}
    (rules : LocalRules) (h : Input l ds0 c a entryState)
    (post : mmapSpec.post a o rs) (frame : ReaderFrame l ds0 H0 .mapped q y.machine)
    (sent : ReaderSentinels l ds0 y.machine.external)
    (ag : Agrees instrs.lifting y) (run : Running y l.tid (TestThread o)) (only : OnlyTask y.machine l.tid) :
    Handoff l q o := by
  let sp := readerSp l ds0
  let base := a.caller.rsp
  have baseEq : base = sp-96 := h.regs.rsp
  have pFloor : 0x419000 + 2304 ≤ sp.toNat := frame.statics.floor
  have low : 0x419000+64 ≤ base.toNat := by
    rw [baseEq,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
    change _ ≤ sp.toNat-96
    omega
  have high : base.toNat+488 ≤ Memory.userLimit := h.map.frame.window.high
  have addr (i : Nat) (hi : i < 488) : (base+BitVec.ofNat 64 i).toNat = base.toNat+i := h.map.frame.addr hi
  have ret := h.map.returned (timerPost post)
  have abi := returnedAbi post
  have view := returnView h.map low (timerPost post)
  have store : o.store = y.machine.external := (running_relation ag run).store
  have inj : AllInjective o.store := store ▸ frame.statics.rodata.inj
  have spR : word o.values 4 = base+8 := abi.2.1
  have dataR : word o.values 14 = base+472 := abi.2.2.2.2.2.2.1.trans h.map.data
  have datapos : (word o.values 14).toNat = base.toNat+472 := dataR ▸ addr 472 (by decide)
  have mx : ctrl o.values = defaultCtrl := (congrArg Prod.snd abi.2.2.2.2.2.2.2.2).trans h.mx
  have lastFrame {W k ds z u} (vm : AtPrefixVM l q ds z u)
      (kept : KeptBytes o.store k W) (writes : ∀ r ∈ W, r.2=8 ∧ (r.1=base ∨ r.1=base+472))
      (hist : TimersExpired k z.machine.external) : ReaderFrame l ds0 H0 .mapped ds z.machine := by
    obtain ⟨pref,ex,atZ,no,_,_,_,safe,pipe,ker⟩ := vm
    refine rules.ofKeptBytes l frame (store ▸ kept) (fun r hr => ?_) hist pref ex atZ no ⟨safe,pipe⟩ ker
    obtain ⟨size,pos⟩ := writes r hr
    rw [size]
    exact frameBounds baseEq pFloor high (depth:=4096) (by decide) (by decide) pos
  have pre : mmapSpec.pre a a.caller.args a.caller.mem := ⟨⟨rfl,rfl⟩,h.map.ready⟩
  have dataview (value : Ptr) := storeView inj value (Nat.le_of_add_right_le low)
    (ptr := word o.values 14) (by rw [datapos]; omega) (.inr datapos)
  by_cases bad : word o.values 0 = -1
  · obtain ⟨w,step,keep⟩ := mmapFail _ _ [] ret.save bad
    let k := memStore o.store (word o.values 14) (-1 : Ptr)
    let last := block 27 (Fn.read_checkpoint.b27 place_read_checkpoint) w k []
    refine ⟨max 1 (Fn.read_checkpoint.counts 20).length,last,k,by decide +kernel,
      ReopenEntry.blockWalk (b:=20) rfl (by check_file_body Fn.read_checkpoint.b20) (by decide +kernel) step,.inr ⟨by decide +kernel,?_⟩⟩
    intro ds z m vm time
    have mem : m = z.machine.external := (running_relation vm.2.2.2.2.1 vm.2.2.2.2.2.1).store
    subst m
    have fr := lastFrame vm (KeptBytes.store o.store (word o.values 14) (-1 : Ptr))
      (fun _ hr => List.mem_singleton.mp hr ▸ ⟨rfl,.inr dataR⟩) time
    have final := (view.trans (dataview (-1))).trans (MemoryView.timers time)
    have dir := Mmap.MmapFile.filePostDirection (timerPost post)
    have controls : ctrl w = defaultCtrl :=
      (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32))
        (keep.get 39 (by decide) (by decide))).trans mx
    obtain ⟨_,_,_,_,ag',run',only',_⟩ := vm
    have eqn := ((running_relation ag' run').boundary.at_knows 39 39
      (by change (39,39) ∈ entryMap (Fn.read_checkpoint.live 27); decide +kernel)).2
    have stack : word w 4 = sp-88 := by
      rw [show word w 4 = word o.values 4 from congrArg (Value.get 64) (keep.get 4 (by decide) (by decide)),spR,baseEq]
      bv_omega
    have fs := (congrArg (Value.get 64) (keep.get 53 (by decide) (by decide))).trans
      ((congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans h.regs.fs)
    have df : w[22].get 1 = 0 := by
      rw [keep.get 22 (by decide) (by decide),dir]; exact h.layout_.2.2.2.2.2.2.1
    constructor
    · exact ⟨ds0,H0,.mapped,w,z.machine.external,_,rfl,.b27 ⟨stack,fs⟩ df,fr,ag',run',only'⟩
    refine ⟨ds0,H0,.mapped,w,z.machine.external,_,z,.mmap,⟨fr,ag',run',only',?_,?_,?_⟩,stack,fs,df⟩
    · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
      exact (congrArg (fun v : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (v.get 32)) eqn.symm).trans controls
    · exact final.exitReads (h.mem.symm ▸ h.reads)
    · exact (final.load (h.mem.symm ▸ h.reads.tid) (.inl (by decide))).trans (h.mem.symm ▸ h.tid)
  · obtain ⟨w,step,keep⟩ := mmapOk _ _ [] ret.save bad
    let k := memStore o.store (word o.values 14) (word o.values 0)
    have rsp : word w 4 = word o.values 4 := congrArg (Value.get 64) (keep.get 4 (by decide) (by decide))
    have push : word w 4-8 = base := by rw [rsp,spR]; bv_omega
    have r8 : Readable k (word w 4+8) 8 := rsp ▸ (readable_memStore_iff (word o.values 0)).mpr ret.weights
    have r19 : Readable k (word w 4+19) 1 := rsp ▸ (readable_memStore_iff (word o.values 0)).mpr ret.classifier
    have wr : Writable code k (word w 4-8) 8 := by rw [rsp]; exact (writable_memStore_iff _).mpr ret.push
    obtain ⟨v,call,dest,config,dataArg,classifier,stackV,keep'⟩ := weightsCall w k [] r19 r8 wr
    let k' := memStore k (word w 4-8) (0x4020d8 : Ptr)
    let last := ProvableZdr.Llama2c.MapWeights.block 0 (Fn.memory_map_weights.b0 ProvableZdr.Llama2c.MapWeights.π) v k' (frames 22 0x4020d8 [])
    have entered (m) : Thread.enterFn image "memory_map_weights" v m (frames 22 0x4020d8 []) = some (last.withStore m) := by
      rw [Thread.enterFn_of_func ProvableZdr.Llama2c.MapWeights.lookup,Thread.enter_of_func ProvableZdr.Llama2c.MapWeights.lookup]; rfl
    rw [entered] at call
    have walk := (ReopenEntry.blockWalk (b:=20) rfl (by check_file_body Fn.read_checkpoint.b20) (by decide +kernel) step).trans
      (ReopenEntry.blockWalk (b:=21) rfl (by check_file_body Fn.read_checkpoint.b21) (by decide +kernel) call)
    have write := KeptBytes.store o.store (word o.values 14) (word o.values 0)
    have pushed := KeptBytes.store k (word w 4-8) (0x4020d8 : Ptr)
    have vw := view.trans (dataview (word o.values 0))
    have pushview := storeView (AllInjective.of_space write.space inj) (0x4020d8 : Ptr)
      (Nat.le_of_add_right_le low) (ptr := word w 4-8) (by rw [push]; omega) (.inl (congrArg BitVec.toNat push))
    refine ⟨max 1 (Fn.read_checkpoint.counts 21).length + max 1 (Fn.read_checkpoint.counts 20).length,last,k',by decide +kernel,walk,.inl ?_⟩
    intro ds z m vm time
    have mem : m = z.machine.external := (running_relation vm.2.2.2.2.1 vm.2.2.2.2.2.1).store
    subst m
    have fr := lastFrame vm (write.trans pushed) (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨rfl,.inr dataR⟩
      · obtain rfl := List.mem_singleton.mp hr; exact ⟨rfl,.inl push⟩) time
    have final := (vw.trans pushview).trans (MemoryView.timers time)
    have cfgAddr : sp+104 = base+200 := by rw [baseEq]; bv_omega
    have cfg := final.config h.map h.mem.symm rfl (cfgAddr ▸ h.header.1)
    have dataCell : memLoad z.machine.external (word o.values 14) 64 = word o.values 0 := by
      apply (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 ..).trans
      apply (pushed.load_disj (AllInjective.of_space write.space inj) ret.save.1 ?_).trans
      · apply memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ret.save
      · intro r hr
        obtain rfl := List.mem_singleton.mp hr
        change (word w 4-8).toNat+8 ≤ Memory.userLimit ∧ NumDisjoint (word o.values 14,8) (word w 4-8,8)
        rw [push]
        exact ⟨by omega,.inr (by change base.toNat+8 ≤ (word o.values 14).toNat; omega)⟩
    obtain ⟨pref,ex,atZ,no,ag',run',only',safe,pipe,ker⟩ := vm
    have sent' := rules.ofKeptBytesSentinels l frame sent (store ▸ write.trans pushed) (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact frameBounds baseEq pFloor high (depth:=96) (by decide) (by decide) (.inr dataR)
      · obtain rfl := List.mem_singleton.mp hr
        exact frameBounds baseEq pFloor high (depth:=96) (by decide) (by decide) (.inl push)) time pref ex atZ no ⟨safe,pipe⟩ ker
    have eqn := ((running_relation ag' run').boundary.at_knows 39 39
      (by change (39,39) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
    have fs : word v 53 = 0x418078 :=
      (congrArg (Value.get 64) ((keep'.get 53 (by decide) (by decide)).trans
        (keep.get 53 (by decide) (by decide)))).trans
        ((congrArg Prod.fst abi.2.2.2.2.2.2.2.2).trans h.regs.fs)
    have df : v[22].get 1 = 0 := by
      rw [keep'.get 22 (by decide) (by decide),keep.get 22 (by decide) (by decide),
        Mmap.MmapFile.filePostDirection (timerPost post)]
      exact h.layout_.2.2.2.2.2.2.1
    have fsdf : let args := argsOf (LinuxUser.Machine.ThreadContext.capture z.machine)
                word args 53 = 0x418078 ∧ args[22].get 1 = 0 := by
      constructor
      · unfold word
        rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
        exact (congrArg (Value.get 64) ((running_relation ag' run').boundary.at_knows 53 53
          (by change (53,53) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2.symm).trans fs
      · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
        exact (congrArg (Value.get 1) ((running_relation ag' run').boundary.at_knows 22 22
          (by change (22,22) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2.symm).trans df
    apply (rules.checkpointMapperCut l (c := ⟨v,z.machine.external⟩) fr pre post ret _ _ _ _ _ bad h.foreign h.tree _ (stackV.trans (push.trans baseEq)) sent' _ _
      (final.exitReads (h.mem.symm ▸ h.reads)) ((final.load (h.mem.symm ▸ h.reads.tid) (.inl (by decide))).trans (h.mem.symm ▸ h.tid))
      fsdf fr.mapperReceipts rfl _ _ (entered _) ag' run' only')
    · rw [← cfgAddr] at cfg
      exact cfg
    · change memLoad _ (sp+104+264) 32 = _
      rw [show sp+104+264 = base+464 by rw [baseEq]; bv_omega]
      exact (final.stackWord h.map 464 32 (by decide) (by decide) (by decide) (.inl (by decide))).trans
        (by change memLoad _ (base+464) 32 = _; rw [baseEq,show sp-96+464=sp+368 by bv_omega]; exact h.fd)
    · change memLoad _ (sp+104+272) 64 = _
      rw [show sp+104+272 = word o.values 14 by rw [dataR,baseEq]; bv_omega]
      exact dataCell
    · change memLoad _ (sp+104+280) 64 = _
      rw [show sp+104+280 = base+480 by rw [baseEq]; bv_omega]
      exact (final.stackWord h.map 480 64 (by decide) (by decide) (by decide) (.inr (by decide))).trans
        (by change memLoad _ (base+480) 64 = _; rw [baseEq,show sp-96+480=sp+384 by bv_omega]; exact h.length)
    · refine ⟨?_,?_,?_,?_⟩
      · change word v 7 = sp+136
        rw [dest,rsp,spR,show base+8+8=base+16 by bv_omega]
        exact (vw.stackWord h.map 16 64 (by decide) (by decide) (by decide) (.inl (by decide))).trans
          (by change memLoad _ (base+16) 64 = _; rw [baseEq]; exact h.layout_.2.2.2.2.2.2.2.1)
      · exact config.trans ((congrArg (Value.get 64) (keep.get 12 (by decide) (by decide))).trans
          (abi.2.2.2.2.1.trans h.layout_.2.1))
      · change word v 2 = _
        rw [dataArg,show word w 0 = word o.values 0 from congrArg (Value.get 64) (keep.get 0 (by decide) (by decide))]
      · change word v 1 = 0
        rw [classifier,rsp,spR,show base+8+19=base+27 by bv_omega]
        have zero : memLoad a.caller.mem (base+27) 8 = 0 := by
          rw [h.mem,baseEq]; exact h.header.2.1
        have kept := vw.stackWord h.map 27 8 (by decide) (by decide) (by decide) (.inl (by decide))
        exact congrArg (BitVec.setWidth 64) (kept.trans zero)
    · exact (congrArg (·.getD {}) time.memory.1).trans (write.trans pushed).space
    · have actual := congrArg (Value.get 64) ((running_relation ag' run').boundary.at_knows 4 4
        (by change (4,4) ∈ entryMap (Fn.memory_map_weights.live 0); decide +kernel)).2
      change word v 4 = reg z.machine .rsp at actual
      rw [←actual,stackV]
      apply ProvableZdr.Llama2c.Main.BuildTokenizerSampler.wordOfLoad (n:=8) (v:=(0x4020d8 : Ptr))
      · rw [push]
        exact final.read (by simpa only [BitVec.add_zero] using h.map.frame.read (i:=0) (n:=8) (by decide) (by decide))
      · decide
      · rw [push,baseEq,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega))]
        change sp.toNat-96+8 ≤ AddressSpace.userAddressLimit
        have top : sp.toNat ≤ AddressSpace.userAddressLimit := frame.statics.top
        omega
      · exact (Musl.memLoad_of_memory time.memory.1 time.memory.2.1 ..).trans
          (memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr)
    · have pipes := (ReopenSites.timerPipes time).trans ((ReopenSites.keptPipes (write.trans pushed)).trans (mmapPipes post))
      rw [h.mem] at pipes
      exact Eq.trans (by unfold Llama2c.pipeBytes KernelData.pipe?; rw [pipes]) h.source
    · obtain ⟨rd,word⟩ := h.header.2.2
      rw [← h.mem] at rd word
      exact ⟨final.read rd,(final.load rd (.inl (by decide))).trans word⟩
    · rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
      apply (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) eqn.symm).trans
      exact (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
        ((keep'.get 39 (by decide) (by decide)).trans (keep.get 39 (by decide) (by decide)))).trans mx

end ProvableZdr.Llama2c.Parts.Checkpoint.MmapSites
