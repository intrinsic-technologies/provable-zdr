import Hkdf.Proofs.Standard.Exact.Start
import ProvableZdr.Gate.Proof.Crypto.Hkdf.InvocationRows

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.ExtractCaller Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A raw state at an exact tick whose whole prefix is paired. -/
abbrev Covered {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (s : RamState) :=
  Advances (returnBoundary initial) tick initial s ∧ PairedPrefix HkdfBody.table (callFrame .extract e)
    (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick GuardOp.live

theorem Covered.atPC {e : Edge} {initial tick s pc} {v : EntryView e.after initial}
    (covered : Covered v tick s) (ip : s.RIP = pc) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live := by
  refine ⟨covered.2,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans covered.1)
  exact ip

abbrev saltOf (args : ExtractArgs) : Option ByteArray := if args.salt.isEmpty then none else some args.salt

/-- The raw state at the inner hash setup, for the Standard extract chain. -/
structure InnerStart (initial s : RamState) (salt : Option ByteArray) : Prop where
  ready : ReadyToStep s
  preserved : Standard.Preserved initial s
  rip : s.RIP = 0x200014be
  block : (⟨(Standard.hmacBase initial).toNat, 64⟩ : MemoryRegion).HasBytes s.external
    (Common.HMAC.xorPad (Common.HMAC.keyBlock (Standard.saltKey salt)) 0x36)

/-- Both key branches reach the inner hash setup at the paired tick, with the
Standard caller state. The long branch uses the supplied long-salt rows. -/
theorem innerStart (longRows : LongSaltDigestPrefix) {args h} {e : Edge} {ret state initial}
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state) :
    ∃ tick s, Covered v tick s ∧ InnerStart initial s (saltOf args) := by
  obtain ⟨p,pre⟩ := facts.valid
  let ctx : Standard.Context initial (saltOf args) _ := ⟨facts.machine.1,facts.machine.2,pre⟩
  obtain ⟨m,midRun,_,preservedM,ripM,spM,rcxM,r8M⟩ := middle_exact ctx
  obtain ⟨_,k,_,setup,_,_,_,invoked,_,_,keySp,keyOut,_,before,_⟩ :=
    EnterKey.run_exact_source false ctx.environment pre preservedM.toRunning ripM spM rcxM r8M
  obtain ⟨_,helper,running,_,prior,_,_,_,invoke,keyCtx,sp,dst,back⟩ :=
    extractKeyInvocationRunning v facts.call facts.machine facts.valid
  have called : Advances (returnBoundary initial) 22 initial helper := prior.trans invoke
  cases Option.some.inj (((midRun.trans setup).trans invoked).symm.trans called)
  have finish {tick t} (path : Advances (returnBoundary initial) tick initial t) (ready : ReadyToStep t)
      (current : Common.CallFrame.Running initial (returnBoundary initial)
        #v[Stack.region initial hkdfSha256Extract.minStackBytes] t)
      (spT : t.regValue .rsp = stackPtr initial - 520)
      (after : MemoryWriteFrame k t #v[registerRegion k .rdi 64, Stack.region k 720])
      (pad : Common.Pad.Pre .v1014a0 (returnBoundary initial) t (stackPtr initial - 400)
        (Common.HMAC.keyBlock (Standard.saltKey (saltOf args))))
      (paired : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (tick+112) 0x200014be GuardOp.live) :
      ∃ tick s, Covered v tick s ∧ InnerStart initial s (saltOf args) := by
    have preservedT := preserved_after_key ctx preservedM before keySp keyOut after current spT
    obtain ⟨u,loop,readyU,preservedU,ripU,block⟩ := inner_after_pad ctx ready preservedT pad
    exact ⟨_,u,⟨path.trans loop,paired.paired⟩,readyU,preservedU,ripU,block⟩
  have padEntry {u} (post : Common.Machine.CalleeResult k u (returnBoundary initial) 64 720)
      (stored : (registerRegion k .rdi 64).HasBytes u.external
        (Common.HMAC.keyBlock (Standard.saltKey (saltOf args)))) :=
    Normalize.to_pad_after_return (v := .v1014a0) pre.stack
      (pre.stackSeparation.2 _ (by simp)).2 running keyCtx post stored KeyContext.standardLayout sp dst back rfl rfl (by
        intro u current ip
        obtain ⟨t,run,ready,_,_,pc,counter,frame,mem⟩ := PadEntry.standard
          (supportedMachine_readyToStep current.machine) current.machine current.loaded keyCtx.outerBoundary ip
        exact ⟨t,run,ready,pc,counter,frame,mem⟩)
  by_cases fits : (Standard.saltKey (saltOf args)).size ≤ 64
  · obtain ⟨c,same⟩ := shortCopyFrom called keyCtx fits
    obtain ⟨u,doneAt,_,post,bytes⟩ := keyReturnTrace c.ctx c.ready
    have elapsed := c.elapsed
    rw [c.alignedSteps] at elapsed
    rw [same] at post bytes
    obtain ⟨t,entered,readyT,currentT,spT,pad,after,_⟩ := padEntry post bytes
    have paired := extractShortInnerPadded v facts.reached facts.endpoint facts.call facts.entry facts.machine
      facts.valid facts.observed facts.footprint fits
    have path : Advances (returnBoundary initial) (66+shortMemcpySteps (Standard.saltKey (saltOf args)).size+2)
        initial t := by
      rw [show 66+shortMemcpySteps _+2 = 22+19+shortMemcpySteps (Standard.saltKey (saltOf args)).size+1+24+2 by omega]
      exact (((c.entered.trans elapsed).trans c.finalJump).trans doneAt).trans entered
    exact finish path readyT currentT spT after pad paired
  · have long : 64 < (Standard.saltKey (saltOf args)).size := by omega
    obtain ⟨out,_,elapsed,ready,paired⟩ := longRows args v facts long called
    obtain ⟨_,_,_,_,_,_,_,finishKey⟩ := extractKeyOutputAt v facts.reached facts.endpoint facts.call facts.machine
      facts.valid facts.footprint keyCtx ready elapsed sp dst back
    have returned := finishKey paired
    obtain ⟨u,exit,_,post,stored⟩ := keyReturnTrace keyCtx ready
    obtain ⟨t,entered,readyT,currentT,spT,pad,after,_⟩ := padEntry post stored
    have path := (elapsed.trans exit).trans entered
    exact finish path readyT currentT spT after pad (extractPadAfterKey v facts.reached facts.endpoint facts.call
      facts.machine facts.valid facts.footprint returned ⟨t,path,pad⟩)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
