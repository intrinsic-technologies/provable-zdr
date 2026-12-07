import Hkdf.Proofs.ExpandFromPrk.Arguments
import Hkdf.Proofs.ExpandFromPrk.InnerPad

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem keepPad [Bindings] {initial s t : RamState} {fuel : Nat}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (running : Running initial s) (args : Arguments initial s)
    (exec : Advances (returnBoundary initial) fuel s t) (ready : ReadyToStep t)
    (frame : AgreesExcept (Pad.components (slot initial 192)) s t) :
    Running initial t ∧ Arguments initial t ∧ stackPtr t = stackPtr s ∧
      MemoryWriteFrame s t #v[slotRegion initial 192 64] := by
  have writes : WritesWithin (Pad.components (slot initial 192)) #v[slotRegion initial 192 64] := by
    intro c hc a ha
    simp only [Pad.components, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    exact ⟨_, Vector.mem_singleton_self _, slot_contains_cover stack (by decide) (by decide) ha⟩
  have footprint := frame.memoryWriteFrame writes
  have run := running.of_agrees exec ready frame (by
    intro c hc a ha
    obtain ⟨r,hr,inside⟩ := writes c hc a ha
    obtain rfl := Vector.mem_singleton.mp hr
    exact ⟨_, Vector.mem_singleton_self _, slotRegion_within stack (by decide) (by decide) inside⟩)
    (stack_avoids avoid) (by simp [Pad.components])
  have keep := args.of_frame stack footprint (by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact ⟨slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide)),
      slotRegion_disjoint stack (by decide) (by decide) (.inr (by decide))⟩)
    (frame.read (n := 64) (r := 12) (by simp [Pad.components]))
    (frame.read (n := 64) (r := 15) (by simp [Pad.components]))
  exact ⟨run, keep, frame.read (n := 64) (r := 4) (by simp [Pad.components]), footprint⟩

/-- Retained caller arguments at the key helper and the two protected spill regions. -/
theorem keyCallArguments [Bindings] {initial s u c : RamState} {key : ByteArray}
    (stack : Stack.Valid initial 2648) (abi : DispatchArgs initial s) (saved : SavedRegisters initial s)
    (sp : stackPtr s = slot initial 376) (prep : (prepareEffect s).Holds s u)
    (push : (callEffect (fun _ => 0x20016320) 0x20001263 u).Holds u c)
    (ctx : Key.Context c (returnBoundary initial) key) (spC : stackPtr c = slot initial 384)
    (dst : c.regValue .rdi = slot initial 192) :
    Arguments initial c ∧ Protects initial #v[registerRegion c .rdi 64, Stack.region c 720] := by
  have argsU := prepareArguments stack abi saved sp prep
  have protects : Protects initial #v[registerRegion c .rdi 64, Stack.region c 720] := by
    intro r hr
    have apart (off size : Nat) (sep : off + 64 ≤ 192 ∨ 192 + size ≤ off) (below : off+8 ≤ 384) :=
      stack_layout_disjoint (savedOffset := off) (savedBytes := size) stack keyLayout spC dst sep below r hr
    exact ⟨apart 48 56 (.inl (by decide)) (by decide), apart 288 16 (.inr (by decide)) (by decide)⟩
  have argsC := argsU.of_frame stack (call_frame ctx.stack push) (by
    intro r hr
    obtain rfl := Vector.mem_singleton.mp hr
    exact protects _ (by simp))
    (push.agrees.read (n := 64) (r := 12) (by simp [callEffect,pushEffect_components]))
    (push.agrees.read (n := 64) (r := 15) (by simp [callEffect,pushEffect_components]))
  exact ⟨argsC,protects⟩

theorem startHash_of_normalization [bindings : Bindings] {initial : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial) (machine : SupportedMachine bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (outside : ¬ InProgram (returnBoundary initial).rip)
    (normalize : ∀ {c : RamState}, Key.Context c (returnBoundary initial) prk →
      ∃ u, CalleeResult c u (returnBoundary initial) 64 720 ∧
        (registerRegion c .rdi 64).HasBytes u.external (HMAC.keyBlock prk)) :
    ∃ t, Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x2000129a ∧ (slotRegion initial 192 64).HasBytes t.external (HMAC.xorPad (HMAC.keyBlock prk) 0x36) := by
  obtain ⟨s,runS,saved,sp,abi,_,branch⟩ := dispatch_with_arguments call machine outside
  obtain ⟨u,c,prep,push,runC,ctx,spC,dst,ret⟩ :=
    enterKey env call enough runS outside abi sp (by simpa only [if_neg (Nat.not_lt.mpr enough)] using branch)
  obtain ⟨argsC,protects⟩ := keyCallArguments call.stack abi saved sp prep push ctx spC dst
  obtain ⟨v,t,runV,spV,frameV,abiV,⟨_,loop⟩,rt,pc,frameT,bytes⟩ :=
    innerPad call runC ctx (normalize ctx) spC dst ret
  have argsV := argsC.of_abi call.stack frameV protects abiV
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨running,args,spT,_⟩ := keepPad call.stack avoid runV argsV loop rt frameT
  exact ⟨t,running,args,spT.trans spV,pc,bytes⟩

end Hkdf.Proofs.ExpandFromPrk
