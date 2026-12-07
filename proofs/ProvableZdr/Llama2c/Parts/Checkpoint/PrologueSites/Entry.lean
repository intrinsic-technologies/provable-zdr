import ProvableZdr.Llama2c.CallLegs.LinkedReentry
import ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites.Walk
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFopen
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations
open Llama2c.Main Llama2c.Main.BuildTokenizerSampler
set_option maxRecDepth 18000
set_option maxHeartbeats 400000

open Mallocng.ScratchDepth.Interior
private theorem spillAtFopen {c above} (win : Window c.mem c.rsp 1216 above) :
    memLoad (entryStore c) ((atFopen c).rsp+16) 64=word c.args 2 := by
  rw [atFopenRsp,show c.rsp-96+16=c.rsp-80 by bv_omega]
  let frame := KeptBytes.store (saved c) (c.rsp-96) (0x401f8c : Ptr)
  have before : Memory.space (saved c)=Memory.space c.mem := by simp only [saved,space_memStore]
  have kept := win.of_space before
  have a : (c.rsp-80).toNat=c.rsp.toNat-80 := win.at_ (k:=80) (by decide)
  have b : (c.rsp-96).toNat=c.rsp.toNat-96 := win.at_ (k:=96) (by decide)
  have wr := win.writeAt (k:=80) (n:=8) (by decide) (by decide)
  apply (frame.load_disj kept.injective wr.1 (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx
    exact ⟨(win.writeAt (k:=96) (n:=8) (by decide) (by decide)).1,.inr (by dsimp only; rw [a,b]; have := win.low; omega)⟩)).trans
  apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
  simp only [writable_memStore_iff]; exact wr

/-- Replay the prologue with all intervening expiries moved before its stack writes. -/
private theorem retime {a m : KernelData} (hist : TimersExpired a m)
    {l ds H s} (slot : CheckpointSlot l ds H s) (files : Concrete.StdioInv l s H)
    (kernel : KernelFacts l s) (safe : Spec.Llama2c.Safe l.initial s l.tid l.ports)
    (current : s.external.current = some l.tid)
    (room : DataRoom s.external H (Budget.need allocationBytes))
    (c : Call) (mem : c.mem = s.external) (atEntry : a = entryStore c)
    (regs : c.rsp = reg s .rsp ∧ word c.args 7 = reg s .rdi ∧ word c.args 53 = 0x418078 ∧ c.args[22].get 1 = 0) :
    ∃ k', TimersExpired c.mem k' ∧
      let c' := {c with mem := k'}
      let ctx := checkpointFopenContext l H c' (reg s .rdi)
      (Fopen.timerSpec l.tid).pre ctx (fopenArgs c.args) m ∧ ctx.caller.ret = 0x401f8c := by
  induction hist generalizing s c with
  | refl =>
    rw [atEntry]
    exact ⟨c.mem,.refl _,checkpointFopenTimerPreAt_of_parts slot files kernel room current c
      regs.1 mem regs.2.1 regs.2.2.1 regs.2.2.2,
      (checkpointFopenCallerAndStatics_of_parts slot files room c regs.1 mem regs.2.2.1).2.2.2⟩
  | @expire a b f opened st dl tm found target armed hist ih =>
    subst a
    obtain ⟨_,stores⟩ := (entryFrame c).eq
    have pick : c.mem.openFiles.openFiles.get? f = some opened := by rw [stores] at found; exact found
    have pickS := mem ▸ pick
    let s' := {s with external := expiredKernel s.external f st dl tm}
    let c' := {c with mem := expiredKernel c.mem f st dl tm}
    have slot' : CheckpointSlot l ds H s' :=
      {slot with rodata := ⟨slot.rodata.access,slot.rodata.byte,slot.rodata.inj⟩
                 locals := localsAfterExpiry slot.locals f st dl tm
                 noOutput := ⟨slot.noOutput.sink, slot.noOutput.stdout, slot.noOutput.stderr⟩}
    have eqn : expiredKernel (entryStore c) f st dl tm = entryStore c' := by
      simp only [entryStore,saved,c',Call.rsp,memStore_expiredKernel]
    obtain ⟨k',h,ready⟩ := ih slot' (stdioAfterExpiry dl tm files pickS target)
      (kernelAfterExpiry dl tm kernel safe pickS target armed) (safeAfterExpiry dl tm safe pickS target)
      current room c' (congrArg (fun k => expiredKernel k f st dl tm) mem) eqn regs
    exact ⟨k',.expire tm pick target armed h,ready⟩

private theorem readControl {l : Launch} {x : State image} {k v}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (FopenThread v k)) :
    (argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39] = v[39] := by
  rw [argsOf_get,LinuxUserProofs.VM.Reg.ofContext_capture]
  exact ((running_relation ag run).boundary.at_knows 39 39 (by
    change (39,39) ∈ entryMap (Fn.fopen.live 0); decide +kernel)).2.symm

private theorem fopenControl (args : Regs) : (fopenArgs args)[39] = args[39] := rfl

private theorem fopenRegs (c : Call) :
    word (fopenArgs c.args) 4 = c.rsp - 96 ∧
    word (fopenArgs c.args) 5 = word c.args 7 ∧
    word (fopenArgs c.args) 12 = word c.args 6 ∧
    word (fopenArgs c.args) 53 = word c.args 53 ∧
    (fopenArgs c.args)[22].get 1 = c.args[22].get 1 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem atEntry {l ds H} (rules : LocalRules) (cut : CutState l .checkpoint ds H)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds)) (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    {now x m} (vm : AtPrefixVM l ds now x (FopenThread (fopenArgs (checkpointReaderCall (atPrefix l ds)).args) m))
    (time : TimersExpired (readerEntryStore l ds) m) :
    fopenEntryAt l now x (FopenThread (fopenArgs (checkpointReaderCall (atPrefix l ds)).args) m) := by
  let s := atPrefix l ds
  let c := checkpointReaderCall s
  let v := fopenArgs c.args
  let sp := readerSp l ds
  let p := reg s .rdi
  have slot : CheckpointSlot l ds H s := cut.extra
  have regs := checkpointReaderCall_regs cut
  obtain ⟨pref,normal,state,noEntry,ag,run,only,safe,pipe,kf⟩ := vm
  have mem : m = x.machine.external := (running_relation ag run).store
  subst m
  have frame := rules.atFopen l cut here ex pref normal state noEntry time ⟨safe,pipe⟩ kf
  obtain ⟨k',times,ready,ret⟩ := retime time slot cut.files cut.kernel here.1.2.2 here.1.1.current
    (checkpointFopenDataRoom cut.heap slot.noHeapSinceLaunch cut.kernel.dataLimit) c rfl rfl
    ⟨regs.1,regs.2.2.2.1,regs.2.2.2.2.2.2.2⟩
  have dest := Destinations.atCheckpoint cut c regs.1 regs.2.2.2.2.1 regs.2.2.2.2.2.1 regs.2.2.2.2.2.2.1
  have entered : Thread.enterFn image "fopen" v x.machine.external (frames 1 0x401f8c []) =
      some (FopenThread v x.machine.external) := by
    rw [Thread.enterFn_of_func Fopen.lookup,Thread.enter_of_func Fopen.lookup]; rfl
  have eq39 := (readControl ag run).trans (fopenControl c.args)
  have ctrl : Prelude.Execution.CallingConvention.mxcsrControlBits
      ((argsOf (LinuxUser.Machine.ThreadContext.capture x.machine))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80 := by
    rw [eq39]
    obtain ⟨flags,eqn⟩ := slot.mx
    change c.args[39].get 32 = _ at eqn
    rw [eqn]
    exact (by decide +kernel : ∀ f : BitVec 6,
      Prelude.Execution.CallingConvention.mxcsrControlBits ((0x1f80 : BitVec 32) ||| f.setWidth 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits 0x1f80) flags
  let top := (sp + 24) + 968
  have win : Window c.mem top 32712 56 := slot.locals.heap.window
  have spEq : c.rsp = top - 992 := by rw [show c.rsp = sp from regs.1]; dsimp only [top]; bv_omega
  have win' : Window c.mem c.rsp 1216 392 := by
    rw [spEq]; exact (win.lower (by decide : 992 ≤ 32712)).shrink (by decide) (by decide)
  have rNat : c.rsp.toNat = top.toNat - 992 := by rw [spEq]; exact win.at_ (by decide)
  have bounds (r) (hr : r ∈ entryWrites c) :
      top.toNat-1088 ≤ r.1.toNat ∧ r.1.toNat+r.2 ≤ c.rsp.toNat := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have all_ : ∀ j ∈ entryOffsets, 8 ≤ j ∧ j ≤ 96 := by decide
    obtain ⟨lo,hi⟩ := all_ j hj
    dsimp only
    rw [win'.at_ (show j ≤ 1216 by omega)]
    have := win.low
    omega
  have tm := time.memory
  have view : Memory.space x.machine.external = Memory.space (entryStore c) := congrArg (·.getD {}) tm.1
  have space := view.trans (entryFrame c).space
  have loads (ptr : Ptr) (n : Nat) : memLoad x.machine.external ptr n = memLoad (entryStore c) ptr n :=
    Musl.memLoad_of_memory tm.1 tm.2.1 ..
  have stable (ptr : Ptr) (n : Nat) (lim : ptr.toNat+n/8 ≤ Memory.userLimit)
      (outside : ptr.toNat+n/8 ≤ top.toNat-1088 ∨ c.rsp.toNat ≤ ptr.toNat) :
      memLoad x.machine.external ptr n = memLoad c.mem ptr n := by
    apply (loads ptr n).trans ((entryFrame c).load_disj win.injective lim ?_)
    intro r hr
    have b := bounds r hr
    have hi := win'.high
    exact ⟨by omega,by unfold NumDisjoint; dsimp only; omega⟩
  have bot : 0x419000 ≤ top.toNat-32712 := slot.locals.layout.stackBase
  have static (ptr : Ptr) (bits : Nat) (lim : ptr.toNat+bits/8 ≤ 0x419000) :=
    stable ptr bits (Nat.le_trans lim (by decide)) (.inl (by omega))
  have rd {a n} : Readable c.mem a n → Readable x.machine.external a n := Musl.Stdio.Exit.readableOfSpace space
  have old := cut.shutdown
  have shutdown : ExitReads x.machine.external :=
    ⟨⟨rd old.fini.1,(static _ _ (by decide)).trans old.fini.2⟩,
     ⟨rd old.weak.1,(static _ _ (by decide)).trans old.weak.2⟩,
     ⟨rd old.lock.1,(static _ _ (by decide)).trans old.lock.2⟩,rd old.tid,rd old.flag⟩
  have tid := (static 0x4180a8 32 (by decide)).trans (cut.tid (by decide))
  have sent (j : Nat) (hj : j = 1729 ∨ j = 1217) :
      memLoad x.machine.external ((sp+24)-BitVec.ofNat 64 j) 8 = memLoad c.mem ((sp+24)-BitVec.ofNat 64 j) 8 := by
    have addr : (sp+24)-BitVec.ofNat 64 j = top - BitVec.ofNat 64 (968+j) := by
      rcases hj with rfl | rfl <;> dsimp [top] <;> bv_normalize
    have pos := win.at_ (show 968+j ≤ 32712 by omega)
    rw [addr]
    apply stable
    · rw [pos]; have := win.high; omega
    · left; rw [pos]; have := win.low; omega
  have pathRead : Readable x.machine.external p 8 := rd slot.modelPath.1
  have above : top.toNat ≤ p.toNat := slot.modelPath.2.2.2.2.1
  have pathLoad := stable p 64 slot.modelPath.1.1 (.inr (by omega))
  have pathBytes := (PathBytes.ofWord (checkpointPathWord slot cut.kernel.toKernelStore)).ofLoad rfl space pathLoad
  obtain ⟨_,store⟩ := (entryFrame c).eq
  have fsys : x.machine.external.fileSystem = c.mem.fileSystem :=
    (expiredFileFrame time).1.trans (by change (entryStore c).fileSystem = _; rw [store])
  have spill : memLoad x.machine.external (sp-96+16) 64 = word c.args 2 := by
    rw [←show c.rsp = sp from regs.1]
    exact (loads _ _).trans (spillAtFopen win')
  obtain ⟨_,_,_,_,inner,depth,_,_⟩ := cut.saved
  have dx := inner.2.2.2.1
  change sp+24 = _ at depth
  have ptr : word c.args 2 = sp+136 := by
    rw [show word c.args 2 = reg s .rdx from argsOf_get64 _ 2 (by decide)]
    change reg (atPrefix l ds) .rdx = _
    rw [dx,←depth]; bv_omega
  obtain ⟨spF,pathF,cfgF,fsF,dfF⟩ := fopenRegs c
  have fs : word v 53 = 0x418078 := fsF.trans regs.2.2.2.2.2.2.2.1
  let a := checkpointFopenContext l H {c with mem := k'} p
  refine ⟨ds,H,a,v,?_,?_,?_,ready,ret,entered,?_,?_,?_⟩
  · exact ⟨frame,ag,run,only,ctrl,shutdown,tid⟩
  · exact ⟨k',times,rfl⟩
  · exact ⟨spF.trans (congrArg (fun p : Ptr => p - 96) regs.1),fs⟩
  · refine ⟨pathF.trans regs.2.2.2.1,cfgF.trans (regs.2.2.1.trans (congrArg (fun a : Ptr => a + 104) regs.1)),
      ?_,?_,?_,fs,dfF.trans regs.2.2.2.2.2.2.2.2,
      spill.trans ptr,(sent 1729 (.inl rfl)).trans slot.locals.sentinels.1,
      (sent 1217 (.inr rfl)).trans slot.locals.sentinels.2⟩
    · exact dest.size.trans (by
        rw [atFopenRsp,show c.rsp = sp from regs.1]
        change sp - 96 + 480 = sp + 384
        bv_omega)
    · exact dest.data.trans (by
        rw [atFopenRsp,show c.rsp = sp from regs.1]
        change sp - 96 + 472 = sp + 376
        bv_omega)
    · exact dest.fd.trans (by
        rw [atFopenRsp,show c.rsp = sp from regs.1]
        change sp - 96 + 464 = sp + 368
        bv_omega)
  · refine ⟨pathRead,pathLoad,?_,slot.inodesUnmapped.of_view space fsys⟩
    change PathBytes (Memory.space x.machine.external) _ p false
    rw [space]
    exact pathBytes
  · have timerPipes {a b : KernelData} (hist : TimersExpired a b) : b.pipes = a.pipes := by
      induction hist with
      | refl => rfl
      | expire _ _ _ _ _ ih => exact ih
    have pipes : x.machine.external.pipes = (atPrefix l ds).external.pipes :=
      (timerPipes time).trans (by change (entryStore c).pipes = c.mem.pipes; rw [store])
    simp only [sourceAt, Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes]

end ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites

namespace ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.ReadCheckpoint.FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck
open Llama2c.ReadCheckpoint.CheckpointReadObligations

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem startWalk {l ds H} (cut : CutState l .checkpoint ds H)
    (here : Here Concrete.carry l .checkpoint (atPrefix l ds))
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted) :
    ∃ x t n, AtPrefixVM l ds ds x t ∧ n ≤ 64 ∧
      PrologueWalk n t (FopenThread (fopenArgs (checkpointReaderCall (atPrefix l ds)).args) (readerEntryStore l ds)) := by
  let s := atPrefix l ds
  let c := checkpointReaderCall s
  let t := Llama2c.ReadCheckpoint.block 0 (Fn.read_checkpoint.b0 place_read_checkpoint) c.args c.mem []
  let x := launchThread image s l.tid (some t)
  obtain ⟨th,ent,ag,run,alone⟩ := enterCutNil here instrs
  have entered : Thread.enter image "read_checkpoint" 0 c.args s.external [] = some t := by
    rw [Thread.enter_of_func Llama2c.ReadCheckpoint.lookup]; rfl
  cases Option.some.inj (ent.symm.trans entered)
  have blockStep := fopenCall c (checkpointRoom cut.extra c (checkpointReaderCall_regs cut).1 rfl) []
  have fopen : Thread.enterFn image "fopen" (fopenArgs c.args) (entryStore c) (frames 1 0x401f8c []) =
      some (FopenThread (fopenArgs c.args) (entryStore c)) := by
    rw [Thread.enterFn_of_func Fopen.lookup,Thread.enter_of_func Fopen.lookup]; rfl
  change t.blockStep image = Thread.Outcome.ofOption (Thread.enterFn image _ _ (entryStore c) _) at blockStep
  rw [fopen] at blockStep
  have steps := StepsN.of_blockStep (F := Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup blockStep
  have writes : BodyKeeps (Fn.read_checkpoint.b0 place_read_checkpoint) := by check_file_body Fn.read_checkpoint.b0
  have walk := PrologueWalk.ofBlock steps rfl (by
    change 0 + max 1 ((Fn.read_checkpoint.counts 0).length - 0) ≤ (Fn.read_checkpoint.counts 0).length
    decide +kernel)
    (CheckpointNative.Locality.read_checkpoint.blocks 0 _ rfl) writes
  exact ⟨x,t,_,⟨List.prefix_refl _,ex,rfl,fun p lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim,
    ag,run,alone,here.1.2.2,here.2.2.1,cut.kernel⟩,by
      change max 1 ((Fn.read_checkpoint.counts 0).length - 0) ≤ 64
      decide,walk⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.PrologueSites
