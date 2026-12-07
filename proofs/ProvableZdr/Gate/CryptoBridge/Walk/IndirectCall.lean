import ProvableZdr.Gate.CryptoBridge.Walk.IndirectWord
import ProvableZdr.Gate.CryptoBridge.Walk.StackPush
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow

namespace ProvableZdr.Gate.CryptoBridge.IndirectCall
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

def slot (pc : BitVec 64) (disp : BitVec 32) := pc + 6 + disp.signExtend 64

abbrev effect {σ : Type} [PhysicalMemory σ] (pc : BitVec 64) (disp : BitVec 32) : X86.State σ → Effect :=
  callEffect (callMemPtr pc (.rip disp)) (pc+6)

abbrev Registered {text} (table : BodyTable text) (pc : BitVec 64) (disp : BitVec 32) :=
  StackRow.Matched table pc (DataCallMemPre pc (.rip disp)) (ForAllInputs (DataCallMemPre pc (.rip disp)))
    (effect pc disp) (effect pc disp)

/-- Recover the pushed continuation and original RSP from the physical effect. -/
theorem progress {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] {pc disp} {s t : X86.State σ}
    (held : (effect pc disp s).Holds s t) :
    t.RIP = callMemPtr pc (.rip disp) s ∧ stackTop t = pc+6 ∧ stackPtr t+8 = stackPtr s :=
  ⟨held.rip, callEffect_stack held⟩

private theorem resolved {σ : Type} [PhysicalMemory σ] {pc disp target} {s : X86.State σ}
    (word : memLoad s.external (slot pc disp) 64 = target) :
    effect pc disp s = StackPush.effect target (.imm (pc+6)) s := by
  have point : callMemPtr pc (.rip disp) s = target := word
  simp only [effect, callEffect, StackPush.effect, pushEffect, point]
  rfl

/-- A measured RIP-relative CALL reads its target in read-only ELF data and pushes
its actual continuation. Each guard, evaluated write and effect refers to the
same full RAM, restricted RAM and Linux successors. -/
theorem reached {h e ret state initial f g n m j r p k live pc disp target} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    (row : Registered (keyBodyTable w key) pc disp) (ip : k.RIP = pc)
    (word : MeasuredWord (operation w).2.image (slot pc disp) target) (ready : KeyReady live r p k)
    (write : DataWritable r (pushAddr r) 8)
    (stack : ∀ a, (Component.mem (pushAddr r) 8).Covers a →
      w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat)
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u ∧ t.RIP = target ∧ q.RIP = target ∧ u.RIP = target ∧
      (effect pc disp r).Holds r t ∧ (effect pc disp p).Holds p q ∧ (effect pc disp (attemptState k i.bits)).Holds k u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, rules, rg, kg, re, ke, free, length⟩ := row.row
  obtain ⟨big, small, _⟩ := here.images key v rc ep call fp src (keyLoadedAtEntry valid)
    (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨floor, limit, targetLow⟩ := word.bounds
  have bigBytes := word.bytes w rfl big
  have smallBytes := word.bytes w rfl small
  have readR := bigBytes.readable limit
  have readP := smallBytes.readable limit
  have targetR : memLoad r.external (slot pc disp) 64 = target := bigBytes.memLoad (by decide) (by decide)
  have targetP : memLoad p.external (slot pc disp) 64 = target := smallBytes.memLoad (by decide) (by decide)
  have resident := keyResidentAtEntry w v rc ep call fp
  have watched (n : Nat) (hn : n < 8) : v.watch (slot pc disp + BitVec.ofNat 64 n) := by
    have loc : (slot pc disp + BitVec.ofNat 64 n).toNat = (slot pc disp).toNat + n := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega)]
    exact here.watchedOperand v fp resident src (by rw [loc]; omega) (.inr (by rw [loc]; omega)) (readP.mem n hn)
  obtain ⟨_, userBound, access, same, _⟩ := StackRow.readWord fp here cur.fullCPU cur.smallCPU readR watched
  have targetK : memLoad (attemptState k i.bits).external (slot pc disp) 64 = target := same.symm.trans targetR
  have all := StackPush.actualWrites (target := target) (value := .imm (pc+6)) r stack
  have sp : pushAddr p = pushAddr r := StackPush.push_eq (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have subWrite := ((here.rawPermissions fp (pushAddr r) 8).2).mp write
  have push := StackPush.writeGuard ip write ((here.space src) ▸ resident) all i (StackPush.push_eq cur.fullCPU.regs.symm)
  have guard : ForAllInputs (DataCallMemPre pc (.rip disp)) (attemptState k i.bits) := by
    intro time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    refine ⟨⟨push time pf, ?_⟩,userBound,access⟩
    change (memLoad (attemptState k i.bits).external (slot pc disp) 64).toNat < 2^47
    rw [targetK]
    omega
  have rawTarget : callMemPtr pc (.rip disp) r = target := targetR
  have subTarget : callMemPtr pc (.rip disp) p = target := targetP
  have raw : DataCallMemPre pc (.rip disp) r := ⟨⟨⟨cur.fullCPU.rip.trans ip, write⟩, rawTarget ▸ targetLow⟩, readR.low, readR.mem⟩
  have little : DataCallMemPre pc (.rip disp) p := ⟨⟨⟨cur.smallCPU.rip.trans ip, sp ▸ subWrite⟩, subTarget ▸ targetLow⟩, readP.low, readP.mem⟩
  have bigEq := (congrFun re r).trans (resolved targetR)
  have subEq := (congrFun re p).trans (resolved targetP)
  have procEq := (congrFun ke (attemptState k i.bits)).trans (resolved targetK)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free length ready.ram ready.shadow ready.kernel i (rg ▸ raw) (rg ▸ little) (kg ▸ guard)
    (bigEq ▸ procEq ▸ StackPush.projected cur.fullCPU ready.flags i) (subEq ▸ procEq ▸ StackPush.projected cur.smallCPU ready.shadowFlags i)
    (bigEq ▸ fun wr hw => (all wr hw).1) (bigEq ▸ fun wr hw => (all wr hw).2)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (congrArg Effect.rip bigEq), right.ramHeld.rip.trans (congrArg Effect.rip subEq),
    left.kernelHeld.rip.trans (congrArg Effect.rip procEq), re ▸ left.ramHeld, re ▸ right.ramHeld, ke ▸ left.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.IndirectCall
