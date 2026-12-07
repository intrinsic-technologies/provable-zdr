import Hkdf.Proofs.ExpandFromPrk.StartHash
import Hkdf.Proofs.Common.ExtractCaller.NormalizedPad
import Hkdf.Proofs.Common.ExtractCaller.PadEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.ExtractCaller Spec Spec.Gate
attribute [local instance] bodyBindings

private theorem shortNormalized {initial s b key tick} (called : Advances b tick initial s)
    (ctx : Key.Context s b key) (fits : key.size ≤ 64) :
    ∃ u, Advances b (tick+19+shortMemcpySteps key.size+1+24) initial u ∧
      CalleeResult s u b 64 720 ∧ (registerRegion s .rdi 64).HasBytes u.external (Common.HMAC.keyBlock key) := by
  obtain ⟨c,same⟩ := shortCopyFrom called ctx fits
  obtain ⟨u,doneAt,_,post,bytes⟩ := keyReturnTrace c.ctx c.ready
  have elapsed := c.elapsed
  rw [c.alignedSteps] at elapsed
  exact ⟨u,((c.entered.trans elapsed).trans c.finalJump).trans doneAt,same ▸ post,same ▸ bytes⟩

theorem extractInnerPadEntry {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    ∃ t, Advances (returnBoundary initial) (66+shortMemcpySteps key.size+2) initial t ∧
      Common.Pad.Pre .v1014a0 (returnBoundary initial) t (stackPtr initial - 400) (Common.HMAC.keyBlock key) := by
  obtain ⟨_,s,running,_,prefixRun,_,_,_,callRun,ctx,sp,dst,retPC⟩ := extractKeyInvocationRunning v call machine valid
  obtain ⟨u,elapsed,post,stored⟩ := shortNormalized (prefixRun.trans callRun) ctx fits
  obtain ⟨_,pre⟩ := valid
  obtain ⟨t,entered,_,_,_,pad,_⟩ := Normalize.to_pad_after_return (v := .v1014a0) pre.stack
    (pre.stackSeparation.2 _ (by simp)).2 running ctx post stored KeyContext.standardLayout sp dst retPC rfl rfl (by
      intro u current ip
      obtain ⟨t,run,ready,_,_,pc,counter,frame,mem⟩ := PadEntry.standard (supportedMachine_readyToStep current.machine)
        current.machine current.loaded ctx.outerBoundary ip
      exact ⟨t,run,ready,pc,counter,frame,mem⟩)
  refine ⟨t,?_,pad⟩
  rw [show 66+shortMemcpySteps _+2 = 21+1+19+shortMemcpySteps (Standard.saltKey
    (if args.salt.isEmpty then none else some args.salt)).size+1+24+2 by omega]
  exact elapsed.trans entered

theorem expandInnerPadState {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (obs : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ t, Advances (returnBoundary initial) 83 initial t ∧ ExpandFromPrk.Running initial t ∧
      ExpandFromPrk.Arguments initial t ∧ stackPtr t = stackPtr initial - 376 ∧
      Common.Pad.Pre .v101270 (returnBoundary initial) t (stackPtr initial - 192) (Common.HMAC.keyBlock args.prk) := by
  obtain ⟨_,pre⟩ := valid
  have supported := Program.SupportedMachine.of_root bodyBindings initial machine.2 machine.1
  have outside := (returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨dispatch,entry,current,saved,stack,abi,_,branch⟩ := ExpandFromPrk.dispatch_with_arguments_exact pre supported outside
  have len : args.prk.size = 32 := obs.2.1
  have pc : dispatch.RIP = 0x20001246 := by simpa only [len,Nat.lt_irrefl,ite_false] using branch
  obtain ⟨_,s,_,setup,_,_,_,invoked,prepare,push,running,ctx,sp,dst,retPC⟩ :=
    ExpandFromPrk.enterKey_exact_source machine.1 pre (by omega) current outside abi stack pc
  obtain ⟨savedArgs,protects⟩ := ExpandFromPrk.keyCallArguments pre.stack abi saved stack prepare push ctx sp dst
  obtain ⟨u,elapsed,post,stored⟩ := shortNormalized ((entry.trans setup).trans invoked) ctx (by omega)
  obtain ⟨t,entered,_,currentT,spT,pad,frame,kept⟩ := Normalize.to_pad_after_return (v := .v101270) pre.stack
    (pre.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 running ctx post stored ExpandFromPrk.keyLayout sp dst retPC rfl rfl (by
      intro u current ip
      have nop : StepEffect (σ := Ram) (fun s => s.RIP = 0x20001268)
          (codeRange 0x20001268 [0x0f,0x1f,0x84,0,0,0,0,0]) (fun _ => nopEffect 0x20001268 8) :=
        nop_m_effect_step _ [] (by decide) (by decide) (.sib 0 (some 0) 0 (.d32 0)) (by decide +kernel) rfl rfl
      obtain ⟨t,run,ready,_,_,pc,counter,frame,mem⟩ := PadEntry.mov_eax_three_nop (offset := 0x1263) nop
        (supportedMachine_readyToStep current.machine) current.machine current.loaded ctx.outerBoundary ip
        (by decide) (by decide +kernel) (by decide +kernel)
      exact ⟨t,run,ready,pc,counter,frame,mem⟩)
  rw [len] at elapsed
  exact ⟨t,elapsed.trans entered,currentT,savedArgs.of_abi pre.stack frame protects kept,spT,pad⟩

theorem expandInnerPadEntry {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (obs : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ t, Advances (returnBoundary initial) 83 initial t ∧
      Common.Pad.Pre .v101270 (returnBoundary initial) t (stackPtr initial - 192) (Common.HMAC.keyBlock args.prk) := by
  obtain ⟨t,path,_,_,_,pad⟩ := expandInnerPadState v call obs machine valid
  exact ⟨t,path,pad⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
