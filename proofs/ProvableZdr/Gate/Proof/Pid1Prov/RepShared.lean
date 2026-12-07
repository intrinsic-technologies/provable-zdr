import ProvableZdr.Gate.Proof.Pid1Prov.TransferEdges
import ProvableZdr.Gate.Proof.Pid1Prov.RepFixed
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.KeepBytes
import ProvableZdr.Gate.Census.Prov.PointerFrame

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census.Prov

def SharedRep.width : SharedRep → Nat
  | .setWords | .copyWords => 8 | _ => 1

def SharedRep.site (p : SharedRep) : PointerStore :=
  (pointerStoreAt p.pc.toNat).get (by cases p <;> decide +kernel)

private theorem SharedRep.registers (p : SharedRep) : RepRegisters p.pc p.width := by
  cases p
  · exact registers406704
  · exact registers406709
  · exact registers40670f
  · exact registers406807
  · exact registers406813
  · exact registers40681c

/-- The entire remainder of this REP instruction fits the caller's object. -/
def RepWindow (obj : ObjectBound) (width : Nat) (h : List Edge) (s : KernelState) : Prop :=
  ∃ a, obj.start.At h a ∧ a + obj.capacity ≤ 2^64 ∧ a ≤ (s.regValue .rdi).toNat ∧
    (s.regValue .rdi).toNat + width * (s.regValue .rcx).toNat ≤ a + obj.capacity

private theorem slotAfterKeep {h g : List Edge} (same : callStack g = callStack h)
    {slot : Slot} {a : Nat} (old : slot.At h a) : slot.At g a := by
  obtain ⟨b, base, addr⟩ := old
  refine ⟨b, ?_, addr⟩
  cases bt : slot.base <;> rw [bt] at base <;> simp_all only [Base.Denotes]

private theorem guardAfterKeep {h g : List Edge} {s u : KernelState} {call : Nat × Nat}
    (same : callStack g = callStack h)
    (bytes : ∀ f ∈ callStack h, ∀ j < 8,
      Control.gateByte u (f.slot + BitVec.ofNat 64 j).toNat =
        Control.gateByte s (f.slot + BitVec.ofNat 64 j).toNat)
    (guard : (returnGuard 0 call).Holds h s (ThreadContext.capture s)) :
    (returnGuard 0 call).Holds g u (ThreadContext.capture u) := by
  obtain ⟨f,a,head,ip,offset,bound,range,old⟩ := returnGuard_iff.mp guard
  refine returnGuard_iff.mpr ⟨f,a,same ▸ head,ip,offset,bound,range,?_⟩
  have sub : f.slot.toNat = a := by
    change (f.edge.before.regValue .rsp - 8).toNat = a
    rw [Sub.Pid1Stack.sub8_toNat (by omega)]
    omega
  intro j small
  have addr : (f.slot + BitVec.ofNat 64 j).toNat = a + j := by
    exact (Sub.Pid1Stack.add_toNat (pc := f.slot) (n := j) (by omega)).trans (by rw [sub])
  exact (addr ▸ bytes f (List.mem_of_getElem? head) j small).trans (old j small)

/-- Use the caller's remaining invocation bound and preserve its saved return word. -/
theorem sharedRepStep (p : SharedRep) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (pc : s.RIP = p.pc) (same : u.RIP = s.RIP)
    (table : HoldsAt gateTable h s (ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es)
    (extent : ∀ alt ∈ p.site.alternatives,
      (∀ call ∈ alt.caller.toList, (returnGuard 0 call).Holds h s (ThreadContext.capture s)) →
        RepWindow alt.object p.width h s) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  let e : Edge := ⟨s,.run i,u,es⟩
  have pcS : (ThreadContext.capture s).RIP = p.pc := pc
  have pcU : (ThreadContext.capture u).RIP = p.pc := same.trans pc
  have lookup : pointerStoreAt p.pc.toNat = some p.site := by cases p <;> rfl
  have kind : p.site.kind = .rep p.width := by cases p <;> rfl
  obtain ⟨alt,listed,_,guards⟩ := pointerStore_of_table table (pcS ▸ lookup)
  obtain ⟨a,start,fit,lower,rest⟩ := extent alt listed guards
  have keep : stackChange e = .keep := stackChange_of_keepPC (by
    change gateKeepsFrames s.RIP.toNat = true
    rw [pc]; cases p <;> decide +kernel)
  have frames : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, keep]; rfl
  have gate := inv.endpoint.refined.machine.gateAt active (by rw [pc]; cases p <;> decide)
    (by rw [pc]; cases p <;> decide)
  have bytes := (Sub.Pid1Stack.gate_keeps_bytes
    (Sub.Pid1Stack.pointerStoreFrame_of_guarded pointerStore_frame_of_table) inv
    src.extra.pid1Frames (fun cut => (src.past cut).1.2.pid1Frames) table active gate step).1
  obtain ⟨nz,dec,inc⟩ := p.registers inv active pc step same
  apply table_of_pointer (pcU ▸ lookup) listed
  · refine ⟨?_,?_,by simp [PointerAlternative.Case]⟩
    · intro fact member
      obtain ⟨call,mem,rfl⟩ := List.mem_map.mp member
      exact guardAfterKeep frames bytes (guards call mem)
    · intro pair mem
      obtain rfl := List.mem_singleton.mp mem
      rw [kind]
      exact repAdvanceCovers (slotAfterKeep frames start) fit (by cases p <;> decide) lower rest nz dec inc
  · apply fixedLanding <;> rw [pcU] <;> cases p <;> decide +kernel

end ProvableZdr.Gate.Proof.Pid1Prov
