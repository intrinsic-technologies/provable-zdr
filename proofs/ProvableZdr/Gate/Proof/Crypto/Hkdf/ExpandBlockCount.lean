import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.StackStore

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The fill path increments the number of SHA blocks. The bulk path adds the count held in RDX. -/
inductive BlockCount where | filled | bulk

namespace BlockCount

def stackRow (pc : BitVec 64) (disp : BitVec 32) (site : BlockCount) : ScalarStore :=
  ⟨pc,8,.sib 4 none 0 (.d32 disp),64,match site with | .filled => .increment | .bulk => .add (.reg 2)⟩

def rowAt (pc : BitVec 64) (site : BlockCount) : ScalarStore := site.stackRow pc 368

def row (site : BlockCount) : ScalarStore := site.rowAt (match site with | .filled => 0x2000f760 | .bulk => 0x2000f796)

theorem registered (site : BlockCount) : site.row.Registered HkdfBody.table := by
  cases site <;> exact ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl

/-- Both arithmetic updates read the old count from the same eight bytes they write.
INC additionally preserves the incoming carry bit. -/
theorem stepAtSlot {e : Edge} {h ret state initial args tick f g n m live} (site : BlockCount) (pc : BitVec 64) (disp : BitVec 32) (offset : Nat)
    (registered : (site.stackRow pc disp).Registered HkdfBody.table) (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live pc 920) (carry : site = .filled → live .CF)
    (address : ∀ r : RamState, stackPtr r = stackPtr initial-920 → (site.stackRow pc disp).addr r = stackPtr initial-BitVec.ofNat 64 offset)
    (fits : offset ≤ Wrapper.expand.stackBudget) (align : offset%8 = 0) (room : 8 ≤ offset := by first | decide | omega) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc + 8) GuardOp.live := by
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick (site.stackRow pc disp).pc live := ⟨base.paired,fun here => (base.position here).1⟩
  apply atPC.advance src
  intro r p k here i
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have before := base.paired.2 here
  have addr := address r (base.position here).2
  have mem := P256.Proofs.Program.stack_sub_writable8 wrap.stack (offset := offset)
    (fun a hit page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a hit (.inr page)) fits align
  have grown := P256.Proofs.Program.writable_of_grow mem (fun a => (here.backed a).1)
  have width : (site.stackRow pc disp).bits/8 = 8 := by
    change 64 / 8 = (8 : Nat)
    decide
  have data : DataWritable r ((site.stackRow pc disp).addr r) ((site.stackRow pc disp).bits/8) := by
    rw [addr,width]
    exact ⟨grown.low,grown.mem,grown.tables⟩
  have noInput (f) : ScalarStore.Incoming (site.stackRow pc disp).op GuardOp.live f → live f := by
    cases site <;> rintro ⟨_,contra⟩ <;> contradiction
  have use (f) (hf : f ∈ ScalarStore.flagReads (site.stackRow pc disp).op) : live f := by
    cases site with
    | bulk => exact (List.not_mem_nil hf).elim
    | filled => exact (List.mem_singleton.mp hf) ▸ carry rfl
  have ready := (show KeyReady (ScalarStore.Incoming (site.stackRow pc disp).op GuardOp.live) r p k from
    ⟨before.ram,before.shadow,before.kernel,fun f h => before.flags f (noInput f h),
      fun f h => before.shadowFlags f (noInput f h)⟩)
  obtain ⟨t,q,u,owned,rd,held,_⟩ := ScalarStore.atDestination (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src here registered (cur.fullCPU.rip.symm.trans (base.position here).1)
    ready (ScalarStore.inputs_of_flags (fun f h => before.flags f (use f h)))
    (ScalarStore.inputs_of_flags (fun f h => before.shadowFlags f (use f h)))
    (by cases site <;> intro _ _ <;> trivial) data
    (fun a hit => stackBytesInsideEntry (im := .hkdf) .expand v wrap.stack (offset := offset) (bytes := 8) fits room
      (by rwa [addr,width] at hit)) i
  exact ⟨t,q,u,owned,rd,held.rip.trans (by cases site <;> rfl)⟩

theorem stepAt {e : Edge} {h ret state initial args tick f g n m live} (site : BlockCount) (pc : BitVec 64)
    (registered : (site.rowAt pc).Registered HkdfBody.table) (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live pc 920) (carry : site = .filled → live .CF) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc + 8) GuardOp.live := by
  apply stepAtSlot site pc 368 552 registered v facts src base carry _ (by decide) (by decide)
  intro r sp
  change stackPtr r+368 = _
  rw [sp]; bv_omega

theorem step {e : Edge} {h ret state initial args tick f g n m live} (site : BlockCount) (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live site.row.pc 920) (carry : site = .filled → live .CF) :
    RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (site.row.pc + 8) GuardOp.live := by
  cases site with
  | filled => exact stepAt .filled 0x2000f760 (registered .filled) v facts src base carry
  | bulk => exact stepAt .bulk 0x2000f796 (registered .bulk) v facts src base carry

end BlockCount
end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
