import ProvableZdr.Llama2c.BuildTokenizer.Machine.CallFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileCall

/-! The builder state at the public fread entry reached by `readWalk`: the
row frame at call depth, the heap and the physical facts, from the calling
state's facts, the walk's expiries and the CALL's return-word store. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine
open LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Img

set_option maxRecDepth 16000

private noncomputable def freadBytes :=
  chunkedRead Img.load1Section.bytes (freadEntry.toNat-0x401000) 4

private theorem freadInside : ∀ x ∈ codeRange freadEntry freadBytes, x ∈ Img.code :=
  codeRange_sub_section (s:=Img.load1Section) (.head _) (freadEntry.toNat-0x401000) 4
    rfl (by decide +kernel) (by decide +kernel) rfl

/-- fread's first instruction resumes from the physical state. -/
theorem freadReentry {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = freadEntry) :
    Reentry x.machine := by
  obtain ⟨task,found,user⟩ := run.user
  obtain ⟨_,cpl,ready,_⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid,resident,all_⟩,processor,syscall⟩ := ag.machine ⟨tid,_,run.position⟩
  obtain ⟨t,found',space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib:=freadBytes)
    · decide +kernel
    · rw [pc]; exact freadInside
    · decide +kernel
    · decide +kernel
  refine ⟨cpl,ready.threadReady clear,processor,syscall,?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?,run.current,found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

/-- Expiries in sequence keep the physical facts. -/
theorem PhysicalFacts.timers {l} {s : KernelState} {k : KernelData} (src : Calls.AllocatorReplies.PhysicalFacts l s)
    (times : TimersExpired s.external k) : Calls.AllocatorReplies.PhysicalFacts l {s with external := k} := by
  generalize hs : s.external = a at times
  induction times generalizing s with
  | refl => subst hs; exact src
  | @expire a a' file opened state deadline time found target armed rest ih =>
    subst hs
    apply ih (s := {s with external := expiredKernel s.external file state deadline time}) _ rfl
    exact ⟨safeAfterExpiry deadline time src.safe found target,pipeFrameAfterExpiry deadline time src.pipe found target,
      ⟨src.space.regions,src.space.ordered,⟨src.space.allocated.files,src.space.allocated.mapped⟩⟩,src.apart⟩

private theorem liveCall (f : Build.Field) :
    ∀ i ∈ ([4,5,22,53] : List Nat), (i,i) ∈ entryMap (Fn.build_tokenizer.live f.label) := by
  cases f <;> decide +kernel

private theorem liveFread : ∀ i ∈ ([4,5,22,53] : List Nat), (i,i) ∈ entryMap (Fn.fread.live 0) := by
  decide +kernel

/-- A live register of the calling block is the machine's. -/
theorem readVal {f} {x : State image} {tid v} (active : AtThread tid x (readThread f v x.machine.external))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4,5,22,53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture x.machine))[i] = v[i] := by
  rw [argsOf_get,Reg.ofContext_capture]
  have live : (i,i) ∈ instrs.knows (readThread f v x.machine.external) := by
    cases f
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 8); exact liveCall .header i member
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 12); exact liveCall .score i member
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 14); exact liveCall .length i member
    · change (i,i) ∈ entryMap (Fn.build_tokenizer.live 17); exact liveCall .piece i member
  exact (active.relation.boundary.at_knows i i live).2.symm

/-- A live register at fread's entry is the machine's. -/
theorem freadVal {f} {y : State image} {tid w m} (active : AtThread tid y (freadTarget f w m))
    (i : Nat) (hi : i < Reg.count) (member : i ∈ ([4,5,22,53] : List Nat)) :
    (argsOf (Machine.ThreadContext.capture y.machine))[i] = w[i] := by
  rw [argsOf_get,Reg.ofContext_capture]
  exact (active.relation.boundary.at_knows i i (liveFread i member)).2.symm

/-- **The builder state at a read's fread entry.** From the calling state `x`
    (frame at body depth, heap, physical facts), the walk's expiries to `k`,
    and the CALL's store of the return word, the reached state `y` has the
    frame at call depth, the heap and the physical facts on the reached prefix. -/
theorem readCallState {l entry H₀ start J f x v p k w y}
    (cut : CutState l .tokenizer entry H₀)
    (frame : TokFrame l entry H₀ start J x.machine) (heap : HeapAt l start J)
    (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine) (init : J.ctx.initDone ≠ 0)
    (ag₀ : Agrees instrs.lifting x) (run₀ : Running x l.tid (readThread f v x.machine.external))
    (plain : f.store v k = k)
    (times : TimersExpired x.machine.external k) (args : Build.ReadArgs f v w k)
    (outside : OutsidePrefix l start p) (state : atPrefix l (start ++ p) = y.machine)
    (stored : y.machine.external = Build.pushed v (f.store v k) f.pc)
    (active : AtThread l.tid y (freadTarget f w (Build.pushed v (f.store v k) f.pc))) :
    TokFrame l entry H₀ (start ++ p) J y.machine 80 ∧ HeapAt l (start ++ p) J ∧
      Calls.AllocatorReplies.PhysicalFacts l y.machine := by
  have act0 : AtThread l.tid x (readThread f v x.machine.external) := ⟨ag₀,run₀⟩
  let g : KernelState := {x.machine with external := k}
  let S := reg (atPrefix l entry) .rsp
  obtain ⟨moved,safe⟩ := frame.timers phys.safe times
  have physG : Calls.AllocatorReplies.PhysicalFacts l g := PhysicalFacts.timers phys times
  have yv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([4,5,22,53] : List Nat)) := freadVal active i hi m
  have xv (i : Nat) (hi : i < Reg.count) (m : i ∈ ([4,5,22,53] : List Nat)) := readVal act0 i hi m
  have rspY : reg y.machine .rsp = Llama2c.word w 4 :=
    (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (yv 4 (by decide) (by decide)))
  have rspX : reg x.machine .rsp = Llama2c.word v 4 :=
    (argsOf_get64 _ 4 (by decide)).symm.trans (congrArg (Value.get 64) (xv 4 (by decide) (by decide)))
  have rbpY : reg y.machine .rbp = reg x.machine .rbp :=
    (argsOf_get64 _ 5 (by decide)).symm.trans ((congrArg (Value.get 64) ((yv 5 (by decide) (by decide)).trans
      (args.bp.trans (xv 5 (by decide) (by decide)).symm))).trans (argsOf_get64 _ 5 (by decide)))
  have fs : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
      Llama2c.word (argsOf (Machine.ThreadContext.capture x.machine)) 53 := by
    have c := congrArg Prod.fst args.controls
    simp only [savedControls] at c
    change Value.get 64 _ = Value.get 64 _
    rw [yv 53 (by decide) (by decide),xv 53 (by decide) (by decide)]
    exact c
  have df : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
      (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 := by
    rw [yv 22 (by decide) (by decide),xv 22 (by decide) (by decide),args.df]
  have v4 : Llama2c.word v 4 = S - BitVec.ofNat 64 72 := rspX.symm.trans frame.rsp
  have slotEq : Build.slot v = S-80 := by
    change Llama2c.word v 4 - 8 = S-80
    rw [v4]; bv_omega
  have rsp : reg y.machine .rsp = reg x.machine .rsp - 8 := by
    rw [rspY,args.stack,rspX]
  have stored' : y.machine.external = memStore k (S-80) f.pc := by rw [stored,plain,←slotEq]
  have re := freadReentry active.agrees active.running (ripOfPc active.agrees active.running
    (show Thread.pc image (freadTarget f w (Build.pushed v (f.store v k) f.pc)) = some freadEntry from rfl))
  have w := moved.heap.window
  have bank : BytesKept g.external y.machine.external (frameKeep (atPrefix l entry)) := by
    rw [stored']; exact frameKeepPushed cut.extra.1 w
  have frame80 := (moved.push (s' := y.machine) stored' rfl rsp rbpY fs df re init bank cut.extra.1.top).travel
    (outsideGap outside)
  have closedStart := frame.outside cut.closed
  have heapY : HeapAt l (start ++ p) J :=
    heapOnMain heap (OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing) (by rw [state]; exact frame80.heap.inv)
  have wr : Writable Img.code k (S-80) (64/8) := by
    rw [show S-80 = (S+8+968)-BitVec.ofNat 64 1056 by bv_omega]
    exact w.writeAt (by decide) (by decide)
  have files : Files k (memStore k (S-80) f.pc) := Files.store ⟨physG.apart,rfl,fun _ _ _ _ => rfl⟩ wr
  have fr := KeptBytes.store k (S-80) f.pc
  obtain ⟨b,eqb⟩ := fr.eq
  have store : y.machine.external = {g.external with backing := y.machine.external.backing} := by
    rw [stored',eqb]
  have space : Memory.space y.machine.external = Memory.space g.external := by rw [store]; rfl
  have pages : y.machine.external.backing.nextPage = g.external.backing.nextPage := by rw [stored']; exact fr.nextPage
  rw [←stored'] at files
  refine ⟨frame80,heapY,physG.backing store ⟨files.2.1,files.2.2⟩ ?_ files.1⟩
  exact ⟨fun q hq => pages ▸ physG.space.allocated.files q (files.2.1 ▸ hq),
    fun a q off found => pages ▸ physG.space.allocated.mapped a q off (space ▸ found)⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
