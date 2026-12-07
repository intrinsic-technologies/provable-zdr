import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandPrepare
import Hkdf.Proofs.Common.ExtractCaller.EnterKey

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec.Program Spec.Gate
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.ExtractCaller
attribute [local instance] bodyBindings

private theorem pushInside {initial u : RamState} {e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    {reserve depth : Nat} (room : Stack.NoUnderflow initial reserve) (space : depth + 8 ≤ reserve)
    (sp : stackPtr u = stackPtr initial - BitVec.ofNat 64 depth) {a : BitVec 64}
    (hit : (Component.mem (pushAddr u) 8).Covers a) :
    (stackPtr e.after).toNat - reserve ≤ a.toNat ∧ a.toNat < (stackPtr e.after).toNat := by
  have dest : pushAddr u = stackPtr initial - BitVec.ofNat 64 (depth + 8) := by
    rw [pushAddr, sp, BitVec.sub_sub, BitVec.ofNat_add]
    rfl
  rw [dest] at hit
  have bounds := stackBytesBelowEntry room space (by omega) hit
  have eq : stackPtr initial = stackPtr e.after := v.registers .rsp
  rwa [eq] at bounds

/-- The extract wrapper reaches its nested key CALL at tick 21, with the exact
push slot and the raw key context established by that same CALL. -/
theorem extractKeyInvocationRunning {initial args e ret} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args) :
    ∃ u t, Hkdf.Proofs.Common.CallFrame.Running initial (returnBoundary initial)
      #v[Stack.region initial Hkdf.Spec.Program.hkdfSha256Extract.minStackBytes] t ∧ t.regValue .rsi = (if args.salt.isEmpty then stackPtr initial - 224 else initial.regValue .rcx) ∧ Advances (returnBoundary initial) 21 initial u ∧ u.RIP = 0x20001492 ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial)
        (Hkdf.Proofs.Standard.saltKey (if args.salt.isEmpty then none else some args.salt)) ∧
      stackPtr t = stackPtr initial - 528 ∧ t.regValue .rdi = stackPtr initial - 400 ∧
      returnBoundary t = ⟨0x20001497, stackPtr initial - 520⟩ := by
  obtain ⟨_, pre⟩ := valid
  let ctx : Hkdf.Proofs.Standard.Context initial _ _ := ⟨machine.1, machine.2, pre⟩
  obtain ⟨allocated, prefixRun, _, running, ip, sp, _, frame⟩ := standard_prologue ctx
  have outside := (Hkdf.Proofs.Standard.returnBoundary_valid ctx).2.2
  obtain ⟨s, spills, _, runningS, _, sameSP, pc, rcx, r8⟩ :=
    (Spill.standardWithStates pre running outside sp ip).2
  have argC : allocated.regValue .rcx = initial.regValue .rcx :=
    frame.read (n := 64) (r := 1) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  have arg8 : allocated.regValue .r8 = initial.regValue .r8 :=
    frame.read (n := 64) (r := 8) (by simp [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame])
  obtain ⟨u,t,source,setup,site,stack,writable,invoked,runningT,key,finalSP,output,target,_⟩ :=
    EnterKey.run_exact_source false ctx.environment pre runningS pc (sameSP.trans sp) (rcx.trans argC) (r8.trans arg8)
  have src : t.regValue .rsi = (if args.salt.isEmpty then stackPtr initial - 224 else initial.regValue .rcx) := by
    cases empty : args.salt.isEmpty <;> simpa [empty,EnterKey.keySource,EnterKey.layout,KeyContext.standardLayout] using source
  refine ⟨u,t,runningT,src,(prefixRun.trans spills).trans setup,site,writable,?_,invoked,key,finalSP,output,target⟩
  intro a hit
  exact .inr (.inl (pushInside v call pre.stack.2.2.1 (depth := 520) (by decide) stack hit))

theorem extractKeyInvocationSource {initial args e ret} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args) :
    ∃ u t, t.regValue .rsi = (if args.salt.isEmpty then stackPtr initial - 224 else initial.regValue .rcx) ∧ Advances (returnBoundary initial) 21 initial u ∧ u.RIP = 0x20001492 ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial)
        (Hkdf.Proofs.Standard.saltKey (if args.salt.isEmpty then none else some args.salt)) ∧
      stackPtr t = stackPtr initial - 528 ∧ t.regValue .rdi = stackPtr initial - 400 ∧
      returnBoundary t = ⟨0x20001497, stackPtr initial - 520⟩ := by
  obtain ⟨u,t,_,post⟩ := extractKeyInvocationRunning v call machine valid
  exact ⟨u,t,post⟩

theorem extractKeyInvocation {initial args e ret} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args) :
    ∃ u t, Advances (returnBoundary initial) 21 initial u ∧ u.RIP = 0x20001492 ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial)
        (Hkdf.Proofs.Standard.saltKey (if args.salt.isEmpty then none else some args.salt)) ∧
      stackPtr t = stackPtr initial - 528 ∧ t.regValue .rdi = stackPtr initial - 400 ∧
      returnBoundary t = ⟨0x20001497, stackPtr initial - 520⟩ := by
  obtain ⟨u,t,_,post⟩ := extractKeyInvocationSource v call machine valid
  exact ⟨u,t,post⟩

/-- An observed 32-byte PRK reaches the expand wrapper's key CALL at tick 17.
The same one-step successor supplies the original PRK to the key helper. -/
theorem expandKeyInvocationRunning {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (observed : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ u t, Hkdf.Proofs.ExpandFromPrk.Running initial t ∧ t.regValue .rsi = initial.regValue .rdi ∧ Advances (returnBoundary initial) 17 initial u ∧ u.RIP = 0x2000125e ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.expand.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial) args.prk ∧ stackPtr t = stackPtr initial - 384 ∧
      t.regValue .rdi = stackPtr initial - 192 ∧ returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  obtain ⟨_, pre⟩ := valid
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial machine.2 machine.1
  have outside := (returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨s, entry, running, _, sp, argsAt, _, branch⟩ :=
    Hkdf.Proofs.ExpandFromPrk.dispatch_with_arguments_exact pre supported outside
  have len : args.prk.size = 32 := observed.2.1
  have pc : s.RIP = 0x20001246 := by simpa only [len, Nat.lt_irrefl, ite_false] using branch
  obtain ⟨u,t,source,setup,site,stack,writable,invoked,_,_,runningT,key,finalSP,output,target⟩ :=
    Hkdf.Proofs.ExpandFromPrk.enterKey_exact_source machine.1 pre (by omega) running outside argsAt sp pc
  refine ⟨u,t,runningT,source,entry.trans setup,site,writable,?_,invoked,key,finalSP,output,target⟩
  intro a hit
  exact .inr (.inl (pushInside v call pre.stack.2.2.1 (depth := 376) (by decide) stack hit))

theorem expandKeyInvocationSource {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (observed : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ u t, t.regValue .rsi = initial.regValue .rdi ∧ Advances (returnBoundary initial) 17 initial u ∧ u.RIP = 0x2000125e ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.expand.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial) args.prk ∧ stackPtr t = stackPtr initial - 384 ∧
      t.regValue .rdi = stackPtr initial - 192 ∧ returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  obtain ⟨u,t,_,post⟩ := expandKeyInvocationRunning v call observed machine valid
  exact ⟨u,t,post⟩

theorem expandKeyInvocation {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (observed : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ u t, Advances (returnBoundary initial) 17 initial u ∧ u.RIP = 0x2000125e ∧
      MemWritable u (pushAddr u) 8 ∧ (∀ a, (Component.mem (pushAddr u) 8).Covers a →
        Wrapper.expand.writeFootprint (CryptoImage.hkdf.output e.after) (stackPtr e.after).toNat
          (stackPtr e.after).toNat a.toNat) ∧ Advances (returnBoundary initial) 1 u t ∧
      Hkdf.Proofs.Key.Context t (returnBoundary initial) args.prk ∧ stackPtr t = stackPtr initial - 384 ∧
      t.regValue .rdi = stackPtr initial - 192 ∧ returnBoundary t = ⟨0x20001263, stackPtr initial - 376⟩ := by
  obtain ⟨u,t,_,post⟩ := expandKeyInvocationSource v call observed machine valid
  exact ⟨u,t,post⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
