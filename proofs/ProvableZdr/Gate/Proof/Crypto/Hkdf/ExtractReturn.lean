import Hkdf.Proofs.Standard.Traced.Return
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractInit
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractCopy
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem stackMove {pc} (measured : moveAt pc = true) : StackBlockRow HkdfBody.table 152 pc := by
  obtain ⟨x,value,checked,ip,op⟩ := registeredMove measured
  exact .move x value checked ip op

theorem copyRows (pc) (member : pc ∈ Hkdf.Proofs.Standard.Extract.Copy.runRows.map _root_.Crypto.BlockRow.pc) : StackBlockRow HkdfBody.table 152 pc := by
  change pc ∈ [0x2000174c, 0x20001754, 0x20001759, 0x20001761, 0x20001766, 0x2000176b, 0x20001773, 0x20001778, 0x2000177d, 0x20001782, 0x20001786, 0x2000178a, 0x2000178e] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .load ⟨0x2000174c, 8, .sib 4 none 0 (.d32 144), 64, 0⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 144 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001759, 8, .sib 4 none 0 (.d32 136), 64, 1⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 136 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact .load ⟨0x20001766, 5, .sib 4 none 0 (.d8 120), 64, 2⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 120 (by decide) (fun _ => rfl)
  · exact .load ⟨0x2000176b, 8, .sib 4 none 0 (.d32 128), 64, 6⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 128 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact .load ⟨0x2000177d, 5, .sib 4 none 0 (.d8 96), 64, 7⟩
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl 96 (by decide) (fun _ => rfl)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact stackMove (by decide)
  · exact stackMove (by decide)

theorem copyStack (pc) (member : pc ∈ Hkdf.Proofs.Standard.Extract.Copy.runRows.map _root_.Crypto.BlockRow.pc) :
    ∃ row, HkdfBody.table.lookup pc.toNat = some row ∧ ∀ k, .reg 4 ∉ (row.effect k).components := by
  change pc ∈ [0x2000174c, 0x20001754, 0x20001759, 0x20001761, 0x20001766, 0x2000176b, 0x20001773, 0x20001778, 0x2000177d, 0x20001782, 0x20001786, 0x2000178a, 0x2000178e] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩

private theorem addRow : RegisterEffect.Sequence HkdfBody.table 1 0x20001791 GuardOp.live 0x20001798 GuardOp.live :=
  .cons (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial) .stop

private abbrev Location {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (depth : Nat) :=
  StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick GuardOp.live pc depth

private theorem pops {e : Edge} {h ret state initial f g n m tick args} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : Location v tick 0x20001798 48) : Location v (tick+6) 0x200017a2 0 := by
  have pop {j d pc len dst} (loc : Location v j pc (d+8))
      (row : StackPop.Registered HkdfBody.table pc len dst) (bound : d+8 ≤ Wrapper.extract.stackBudget) :
      Location v (j+1) (pc+BitVec.ofNat 64 len) d :=
    popLocated (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine facts.valid
      facts.footprint src loc row bound
  have bx := pop (d := 40) base (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have r12 := pop (d := 32) bx (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have r13 := pop (d := 24) r12 (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have r14 := pop (d := 16) r13 (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have r15 := pop (d := 8) r14 (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  exact pop (d := 0) r15 (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)

/-- From the finalizer's return: the output copy, frame release, six restores
and the wrapper's boundary RET, which ends the selected run. -/
theorem rowsAfterDigest {args h} {e : Edge} {ret state initial} {inputs : Array Hkdf.Spec.Program.Input} {tick s digest fuel final first}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (ctx : Standard.Context initial (saltOf args) inputs)
    (base : Covered v tick s) (ready : Standard.Finalize.DigestReady initial s digest)
    (run : UniqueExecution initial fuel final) : RowsBetween .extract v first fuel := by
  have key : (operation .extract).2.image ≠ .aesGcm := by decide
  have outside := (Standard.returnBoundary_valid ctx).2.2
  obtain ⟨_,_,completed⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint completed
  obtain ⟨c,u,t,copyRun,_,readyC,copyEffect,epiRun,ripU,spU,top,readU,low,returned⟩ :=
    Standard.Extract.finish_exact (digest := digest) ctx ready.toState ready.rip ready.rsp ready.outputPointer ready.bytes
      _ extractCopyRegistered.restrict
  -- copy rows
  have ptr : Standard.Extract.Copy.outputPtr s = initial.regValue .r9 := by
    change memLoad s.external (stackPtr s + 96) 64 = _
    rw [ready.rsp]
    exact ready.outputPointer
  obtain ⟨c',run',_,siteTrace⟩ := extractCopySiteTrace outside (supportedMachine_readyToStep ready.machine)
    ready.loaded (Standard.Extract.copy_pre ctx ready.toState ready.rip ready.rsp ready.outputPointer)
  cases Option.some.inj (run'.symm.trans copyRun)
  have spS : stackPtr s = stackPtr initial - BitVec.ofNat 64 520 := ready.rsp
  have framed : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict Standard.Extract.Copy.runRows
      HkdfBody.table.guardedRamWrites?) (returnBoundary initial) s 13 (fun a => callFrame .extract e a.toNat) := by
    apply siteTrace.mono
    intro a hit
    rcases hit with stack | output
    · obtain ⟨i, hi, rfl⟩ := stack
      have base : rspOf s = stackPtr initial - BitVec.ofNat 64 520 := spS
      rw [base,show (stackPtr initial - BitVec.ofNat 64 520 + 16 : BitVec 64) = stackPtr initial - BitVec.ofNat 64 504 by
        bv_omega]
      exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 504) (bytes := 32)
        (by decide) (by decide) ⟨i,hi,rfl⟩
    · rw [ptr] at output
      have inside := Standard.Extract.output_contains ctx output
      change (initial.regValue .r9).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .r9).toNat + 32 at inside
      apply Or.inl
      have entry : e.after.RIP.toNat = 0x20001420 := facts.entry
      simp only [CryptoImage.output, entry, ite_true, inRange]
      exact v.registers .r9 ▸ inside
  have copied := stackBlockPrefix (w := .extract) key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src _ copyRows copyStack base.1 framed (depth := 520) spS (by decide) (by decide) base.2
  have pathC := base.1.trans copyRun
  have spC : stackPtr c = stackPtr initial - BitVec.ofNat 64 520 :=
    ((Standard.Extract.copy_agrees ready.rsp ptr copyEffect).read (n := 64) (r := 4)
      (by simp [Standard.Extract.copyComponents])).trans ready.rsp
  have ripC : c.RIP = 0x20001791 := copyEffect.rip
  have released := addRow.run (w := .extract) key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (show RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+13) 0x20001791 GuardOp.live from ⟨copied,fun here => by
        cases Option.some.inj (here.rawAdvances.1.symm.trans pathC); exact ripC⟩)
  have loc : Location v (tick+13+1) 0x20001798 48 := by
    refine ⟨released.paired,?_⟩
    intro r p k here
    have loaded : ProgramLoaded c := by
      intro a b hb
      exact (Common.Machine.programLoaded_of_separation (Standard.Extract.copy_writeFrame ctx
        (Standard.Extract.copy_agrees ready.rsp ptr copyEffect)) ready.loaded ctx.call.outputSeparation) a b hb
    obtain ⟨a,one,_,held⟩ := (Standard.Extract.Epilogue.Traced.addStep 0x20001791 rfl).advances readyC
      (programText_slice (programLoaded_codeIn loaded) 0x1791 _ (by decide) (by decide +kernel)) ripC
      (boundary_ne_program outside (inProgram_of_textOffset 0x1798 (by decide)))
    cases Option.some.inj (here.rawAdvances.1.symm.trans (pathC.trans one))
    have stack : stackPtr r = stackPtr c + 472 := held.writes
    exact ⟨released.rip here,by rw [stack,spC]; bv_omega⟩
  have atRet := pops v facts src loc
  have pathRet := pathC.trans epiRun
  obtain ⟨b,hb,_,least⟩ := run
  cases Except.ok.inj (hb.symm.trans (Standard.returnBoundary_valid ctx).1)
  have limit := (least _ _ (pathRet.returns returned)).1
  intro j r p k _ short here i
  by_cases before : j < tick+13+1+6
  · exact atRet.paired.1 here before i
  have eqTick : j = tick+13+1+6 := by omega
  subst j
  cases Option.some.inj (here.rawAdvances.1.symm.trans pathRet)
  obtain ⟨rip,ptrK⟩ := atRet.position here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨full,small,text,_⟩ := here.images key v facts.reached facts.endpoint facts.call facts.footprint src
    (keyLoadedAtEntry facts.valid) (keyLoadedAtEntry (keyRunnerValid .extract key facts.footprint facts.machine facts.valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨t,h,_⟩ := (deploymentAtCall facts.reached facts.endpoint facts.call).user; exact ⟨t,h⟩)
  obtain ⟨read,watch⟩ := keyStackWord key v facts.reached facts.endpoint facts.call facts.valid facts.footprint src here ptrK (by decide)
  have sameSP : stackPtr k = stackPtr u := congrArg (fun regs => regs[gprIndex 4]) cur.fullCPU.regs.symm
  have sameWord : stackTop u = stackTop k := by
    change memLoad u.external (stackPtr u) 64 = memLoad k.external (stackPtr k) 64
    rw [sameSP]
    exact cur.fullCPU.bytes.load _ 64 watch
  have row : ∃ row, HkdfBody.table.lookup 0x200017a2 = some row ∧ row.bytes = [0xc3] := ⟨_,rfl,rfl⟩
  obtain ⟨row,found,bytes⟩ := row
  have pcK : k.RIP = 0x200017a2 := cur.fullCPU.rip.symm.trans rip
  have rd := atRet.paired.2 here
  obtain ⟨t,q,u,owned,_⟩ := keyReturnRow key cur (by rw [pcK]; exact found) bytes full small text ref sel rd.ram rd.shadow rd.kernel
    (sameSP ▸ watch) (sameSP ▸ read.low) (sameWord ▸ low) i
  exact ⟨t,q,u,owned⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
