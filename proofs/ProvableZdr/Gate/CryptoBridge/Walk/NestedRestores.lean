import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.StackPop
import ProvableZdr.Gate.CryptoBridge.Walk.StackReturn
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private abbrev owned (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
variable {before callee reserve tick pc live depth}
  (path : Advances (returnBoundary initial) before initial callee) (past : before ≤ tick)
  (stack : Stack.Valid callee reserve) (contained : ∀ a, (Stack.region callee reserve).Contains a → owned w e a)
  (start : AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick pc live)

include key v rc ep call machine valid fp src path past stack contained start in
/-- Pop one saved register relative to a nested callee's own entry. -/
theorem popWithin {len dst}
    (site : StackPop.Registered (keyBodyTable w key) pc len dst)
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 (depth+8))
    (fits : depth+8 ≤ reserve) :
    AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) (pc+BitVec.ofNat 64 len) live ∧
    ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 depth := by
  have step {r p k} (here : KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (owned w e) r p k i t q u ∧
        KeyReady live t q u ∧ t.RIP = pc+BitVec.ofNat 64 len ∧ stackPtr t = stackPtr callee - BitVec.ofNat 64 depth := by
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr := position here
    obtain ⟨data,watch⟩ := calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here path past stack
      contained fits (by omega : 8 ≤ (depth+8)+8)
    obtain ⟨t,q,u,owned,ready,held,_⟩ := StackPop.reached key v rc ep call machine valid fp src here site
      (cur.fullCPU.rip.symm.trans (start.rip here)) (start.paired.2 here) (addr ▸ data) (addr ▸ watch) i
    obtain ⟨_,sp,ip⟩ := StackPop.progress held
    refine ⟨t,q,u,owned,ready,ip,?_⟩
    rw [sp,addr,BitVec.ofNat_add,← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  constructor
  · apply start.advance src
    intro r p k here i
    obtain ⟨t,q,u,owned,ready,ip,_⟩ := step here i
    exact ⟨t,q,u,owned,ready,ip⟩
  · intro r p k here
    apply here.afterOne src (fun r _ _ => stackPtr r = stackPtr callee - BitVec.ofNat 64 depth)
      (fun _ old => old)
    intro r p k prev i
    obtain ⟨t,q,u,owned,_,_,sp⟩ := step prev i
    exact ⟨t,q,u,owned,sp⟩

include key v rc ep call machine valid fp src path past stack contained start in
/-- Execute a nested C3 and return to its measured stack word, with the
same live flags. Depth zero handles RET from the active callee itself. -/
theorem returnWithin {target}
    (site : ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧ row.bytes = [0xc3])
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → stackPtr r = stackPtr callee - BitVec.ofNat 64 depth ∧ stackTop r = target)
    (fits : depth ≤ reserve) (low : target.toNat < 2^32) :
    AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) target live := by
  apply start.advance src
  intro r p k here i
  obtain ⟨addr,word⟩ := position here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨full,small,code,_⟩ := here.images key v rc ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall rc ep call).user; exact ⟨x,h⟩)
  obtain ⟨data,watched⟩ := calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here path past
    stack contained fits (by omega : 8 ≤ depth+8)
  have sp : stackPtr k = stackPtr r := congrArg (fun regs => regs[gprIndex 4]) cur.fullCPU.regs.symm
  have watch : ∀ j < 8, v.watch (stackPtr r+BitVec.ofNat 64 j) := addr ▸ watched
  have same : stackTop r = stackTop k := by
    change memLoad r.external (stackPtr r) 64 = memLoad k.external (stackPtr k) 64
    rw [sp]
    exact cur.fullCPU.bytes.load _ 64 watch
  have targetK := same.symm.trans word
  obtain ⟨row,found,encoding⟩ := site
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (start.rip here)
  obtain ⟨t,q,u,owned,ready,rip,_⟩ := StackReturn.reached key cur (ip ▸ found) encoding full small code ref sel
    (start.paired.2 here) (sp ▸ watch) (by rw [sp,addr]; exact data.low) (targetK ▸ low) i
  exact ⟨t,q,u,owned,ready,rip.trans targetK⟩

end
end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
