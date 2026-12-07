import Hkdf.Proofs.ExpandFromPrk.ReturnFromBody
import Hkdf.Proofs.ExpandFromPrk.BodyPre
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.StackSlots ExpandFromPrk Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem statusRows : RegisterEffect.Sequence HkdfBody.table 3 0x20001401 GuardOp.live 0x2000140d GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x20001404) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .write (fun _ => True)) (target := 0x20001406) (after := GuardOp.live)
    (by check_register_row) (fun _ _ => trivial)
  exact .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private abbrev Location {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (depth : Nat) :=
  StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick GuardOp.live pc depth

private theorem pops {e : Edge} {h ret state initial f g n m tick args} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : Location v tick 0x2000140d 48) : Location v (tick+6) 0x20001417 0 := by
  have pop {j d pc len dst} (loc : Location v j pc (d+8))
      (row : StackPop.Registered HkdfBody.table pc len dst) (bound : d+8 ≤ Wrapper.expand.stackBudget) :
      Location v (j+1) (pc+BitVec.ofNat 64 len) d :=
    popLocated (w := .expand) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src loc row bound
  have bx := pop (d := 40) base (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have r12 := pop (d := 32) bx (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have r13 := pop (d := 24) r12 (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have r14 := pop (d := 16) r13 (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have r15 := pop (d := 8) r14 (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  exact pop (d := 0) r15 (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)

/-- The fitted output has returned from the body. Convert AL, release 328 bytes,
restore all six nonvolatile words, and pair the wrapper's boundary RET. -/
theorem rowsAfterBody {e : Edge} {h ret state initial args c d tick fuel final first} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (core : ReadyBody initial c args.prk)
    {inputs : Array Hkdf.Spec.Program.Input}
    (pre : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial args.prk inputs args.length)
    (result : NewExpand.ExpandResult c d (returnBoundary initial) args.prk (concatenation inputs) args.length)
    (base : Covered v tick d) (run : UniqueExecution initial fuel final) : RowsBetween .expand v first fuel := by
  have key : (operation .expand).2.image ≠ .aesGcm := by decide
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial facts.machine.2 facts.machine.1
  have rd := supportedMachine_readyToStep supported
  have boundary := returnBoundary_valid rd pre.stack pre.returnAddress
  have outside := boundary.2.2
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args key v facts.reached facts.endpoint facts.call facts.machine facts.valid
    facts.footprint run
  have enough : 32 ≤ args.prk.size := Nat.le_of_eq facts.observed.2.1.symm
  obtain ⟨saved,_⟩ := bodyFrame pre enough core.toBodyEntry result
  have ip : d.RIP = 0x20001401 := by rw [result.rip,core.boundary]
  have sp : stackPtr d = stackPtr initial - 376 := by rw [show stackPtr d = _ from result.rsp,core.boundary]
  obtain ⟨u,status,readyU,pc,_,kept⟩ := expandStatus (supportedMachine_readyToStep result.machine) result.loaded ip outside
  have noMem : ∀ a c, c ∈ ([.reg 0,.flags,.rip] : List Component) → ¬ c.Covers a := by simp [Component.Covers]
  have loaded : ProgramLoaded u := fun a b hin => (Crypto.Compat.ram_byte_unchanged kept a (noMem a)).trans (result.loaded a b hin)
  have spU : stackPtr u = stackPtr initial - 376 := (kept.read (n := 64) (r := 4) (by decide)).trans sp
  obtain ⟨rret,out,seven,_,_,target,doneAt,_⟩ := finishReturnObserved pre.stack pre.returnAddress
    (saved.of_agrees kept noMem) spU pc (supportedMachine_of_ready_agrees result.machine readyU kept) loaded
    (kept.directionFlagClear (by decide) result.abi.2.1) (fun a ha => kept.grow _ (result.allocated a (core.run.allocated a ha)))
  have through := base.1.trans status
  have released := statusRows.run (w := .expand) key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (base.atPC ip)
  have loc : Location v (tick+3) 0x2000140d 48 := by
    refine ⟨released.paired,?_⟩
    intro r p k here
    obtain ⟨a,one,_,held⟩ := (add_r64_imm32_effect_step 0x20001406 0x48 0xc4 328
      (by simp [RexWPrefix]) rfl rfl).advances readyU (programText_slice (programLoaded_codeIn loaded)
      0x1406 _ (by decide) (by decide +kernel)) pc (boundary_ne_program outside (inProgram_of_textOffset 0x140d (by decide)))
    cases Option.some.inj (here.rawAdvances.1.symm.trans (through.trans one))
    have stack : stackPtr r = stackPtr u + 328 := held.writes
    exact ⟨released.rip here,by rw [stack,spU]; bv_omega⟩
  have atRet := pops v facts src loc
  have pathRet := through.trans seven
  obtain ⟨b,hb,_,least⟩ := run
  cases Except.ok.inj (hb.symm.trans boundary.1)
  have limit := (least _ _ (pathRet.returns doneAt)).1
  intro j r p k _ short here i
  by_cases before : j < tick+9
  · exact atRet.paired.1 here before i
  have eqTick : j = tick+9 := by omega
  subst j
  cases Option.some.inj (here.rawAdvances.1.symm.trans pathRet)
  obtain ⟨rip,ptr⟩ := atRet.position here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨full,small,text,_⟩ := here.images key v facts.reached facts.endpoint facts.call facts.footprint src
    (keyLoadedAtEntry facts.valid) (keyLoadedAtEntry (keyRunnerValid .expand key facts.footprint facts.machine facts.valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨t,h,_⟩ := (deploymentAtCall facts.reached facts.endpoint facts.call).user; exact ⟨t,h⟩)
  obtain ⟨read,watch⟩ := keyStackWord key v facts.reached facts.endpoint facts.call facts.valid facts.footprint src here ptr (by decide)
  have sameSP : stackPtr k = stackPtr rret := congrArg (fun regs => regs[gprIndex 4]) cur.fullCPU.regs.symm
  have sameWord : stackTop rret = stackTop k := by
    change memLoad rret.external (stackPtr rret) 64 = memLoad k.external (stackPtr k) 64
    rw [sameSP]
    exact cur.fullCPU.bytes.load _ 64 watch
  have row : ∃ row, HkdfBody.table.lookup 0x20001417 = some row ∧ row.bytes = [0xc3] := ⟨_,rfl,rfl⟩
  obtain ⟨row,found,bytes⟩ := row
  have pcK : k.RIP = 0x20001417 := cur.fullCPU.rip.symm.trans rip
  have rd := atRet.paired.2 here
  obtain ⟨t,q,u,owned,_⟩ := keyReturnRow key cur (by rw [pcK]; exact found) bytes full small text ref sel rd.ram rd.shadow rd.kernel
    (sameSP ▸ watch) (sameSP ▸ read.low) (sameWord ▸ target) i
  exact ⟨t,q,u,owned⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
