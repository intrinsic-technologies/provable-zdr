import Hkdf.Proofs.Standard.Traced.Finalizer.Entry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractUpdateRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractFinalize
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

/-! The HMAC finalizer callee at 0x2000dd90 on the paired run: its five saves, the
frame setup and the context memcpy. -/

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.Memory Spec Spec.Gate
attribute [local instance] bodyBindings

/-- Inside the finalizer frame RSP is 936 bytes below the wrapper entry. -/
abbrev AtF {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (depth : Nat) :=
  StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    tick GuardOp.live pc depth

theorem locateAt {e : Edge} {initial tick s pc depth} {v : EntryView e.after initial} (cov : Covered v tick s)
    (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 depth) : AtF v tick pc depth := by
  refine ⟨cov.2,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans cov.1)
  exact ⟨ip,sp⟩

def saveSites : List StackPush.Site :=
  [⟨0x2000dd90,0x2000dd92,.reg 15⟩, ⟨0x2000dd92,0x2000dd94,.reg 14⟩,
   ⟨0x2000dd94,0x2000dd96,.reg 13⟩, ⟨0x2000dd96,0x2000dd98,.reg 12⟩, ⟨0x2000dd98,0x2000dd99,.reg 3⟩]

theorem saveSequence : StackPush.Sequence HkdfBody.table saveSites 0x2000dd90 0x2000dd99 := by
  repeat' apply StackPush.Sequence.cons (StackPush.register rfl rfl rfl)
  exact .stop

private theorem frameSetup : RegisterEffect.Sequence HkdfBody.table 4 0x2000dd99 GuardOp.live 0x2000ddad GuardOp.live := by
  apply RegisterEffect.Sequence.cons (target := 0x2000dda0) (after := GuardOp.live) (action := .write (fun _ => True))
    (by check_register_row) (fun _ _ => trivial)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dda3) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000dda8) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

section
variable {e : Edge} {h ret state initial args f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include facts src

/-- A memcpy reached through its GOT slot from any depth of the extract stack. -/
theorem gotMemcpy {u a : RamState} {tick size depth reserve pc disp} (cov : Covered v tick u) (ip : u.RIP = pc)
    (reg : IndirectCall.Registered HkdfBody.table pc disp)
    (word : IndirectCall.MeasuredWord .hkdf (IndirectCall.slot pc disp) 0x2000dd60)
    (write : MemWritable u (pushAddr u) 8) (push : pushAddr u = stackPtr initial - BitVec.ofNat 64 (depth+8))
    (one : Advances (returnBoundary initial) 1 u a)
    (spA : stackPtr a = stackPtr initial - BitVec.ofNat 64 (depth+8)) (fit : depth+8 ≤ Wrapper.extract.stackBudget)
    (pre : CalleePre a (returnBoundary initial) 0x2000dd60 size size reserve)
    (len : a.regValue .rdx = BitVec.ofNat 64 size) (low : size < 2^32)
    (read : ∀ j < size, v.watch (rsi.read a + BitVec.ofNat 64 j))
    (out : ∀ addr, (Component.mem (rdi.read a) size).Covers addr → callFrame .extract e addr.toNat) :
    ∃ t, Sel v t ∧ CalleeResult a t (returnBoundary initial) size reserve ∧
      (∀ j < size, t.external[a.regValue .rdi + BitVec.ofNat 64 j]? = a.external[a.regValue .rsi + BitVec.ofNat 64 j]?) ∧
      AgreesExcept (Common.Memory.Copy.copyComponents a size ++ [.reg 4, .rip]) a t := by
  have stk := stackOfValid .extract facts.valid
  obtain ⟨called,_⟩ := memoryCalledAt (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src (cov.atPC ip) reg word cov.1 write (depth := depth+8) push (by
      intro addr hit
      rw [push] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v stk fit (by omega) hit)
  have path := cov.1.trans one
  have returned := memcpyPrefix (w := .extract) (by decide) rfl v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src pre len low path (depth := depth) spA fit read out called
  obtain ⟨t,elapsed,result,bytes,frame⟩ := (memcpy_with_ticks pre len low).1
  exact ⟨t,⟨_,path.trans elapsed,returned.paired⟩,result,bytes,frame⟩

/-- The finalizer's saves, frame setup and context copy on the paired run. -/
theorem entry {tick c} {key message : ByteArray}
    (entered : AtF v tick 0x2000dd90 528) (path : Advances (returnBoundary initial) tick initial c)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd90 144 176 1264) (sp : stackPtr c = stackPtr initial - 528)
    (si : c.regValue .rsi = stackPtr initial - 192) (hmac : Common.HmacAt c (c.regValue .rsi) key message) :
    ∃ t, Sel v t ∧ Common.CallFrame.Running c (returnBoundary initial)
        #v[registerRegion c .rdi 176, Stack.region c 1264] t ∧
      t.RIP = 0x2000ddb3 ∧ stackPtr t = stackPtr c - 408 ∧ t.regValue .rbx = c.regValue .rdi ∧
      Common.HmacAt t (stackPtr c - 336) key message ∧
      (∀ i < 48, t.external[stackPtr c - 40 + BitVec.ofNat 64 i]? =
        (Standard.Finalize.Hmac.savedMemory c)[stackPtr c - 40 + BitVec.ofNat 64 i]?) ∧
      t.regValue .rbp = c.regValue .rbp ∧ t.MXCSR = c.MXCSR ∧ t.FP87_Control = c.FP87_Control := by
  obtain ⟨_,wrap⟩ := facts.valid
  have stk := stackOfValid .extract facts.valid
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a ha (.inr page)
  apply Standard.Finalize.Hmac.copy_input_with pre hmac (Sel v)
  · intro s run _ _
    have saved := StackPush.Sequence.run (w := .extract) (by decide) v facts.reached facts.endpoint facts.call
      facts.machine facts.valid facts.footprint src saveSequence (tick := tick) (depth := 528) entered pages
      (by decide) (by decide)
    exact ⟨_,path.trans run,saved.paired⟩
  · rintro s u ⟨k,cov⟩ ip _ run
    have done := RegisterEffect.Sequence.run (w := .extract) (tick := k) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src frameSetup (cov.atPC ip)
    exact ⟨_,cov.1.trans run,done.paired⟩
  · rintro u a ⟨k,cov⟩ ip _ write push one spA preA len siA diA
    obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x2000ddad,0xff3565,0x2000dd60⟩) (by decide)
    exact gotMemcpy v facts src cov ip reg word write (depth := 936)
      (by rw [push,sp,BitVec.sub_sub]; rfl) one (by rw [spA,sp,BitVec.sub_sub]; rfl) (by decide) preA len (by decide)
      (by
        intro j hj
        rw [show rsi.read a = stackPtr initial - 192 from siA.trans si]
        exact stackWatched v facts src (off := 192) (bytes := 144) (by decide) (by decide) hj)
      (by
        intro addr hit
        have dst : rdi.read a = stackPtr initial - BitVec.ofNat 64 864 := by
          rw [show rdi.read a = stackPtr c - 336 from diA,sp,BitVec.sub_sub]; rfl
        rw [dst] at hit
        exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 864) (bytes := 144) (by decide) (by decide) hit)

end
end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer
