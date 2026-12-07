import ProvableZdr.Gate.Proof.Pid1Prov.MemcpyExtent
import ProvableZdr.Gate.Proof.Pid1Prov.RepDynamicArguments
import ProvableZdr.Gate.Proof.Pid1Prov.RepShared
import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Contracts.Receive.AttestDrawLifetime

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov CryptoBridge ProvableZdr.Gate.Contracts.Wire

inductive MemcpyCaller where
  | retryKey | retrySig | retryMessage | boot | derive | attest | session | loadKey | loadSig | tstr | bstr

def MemcpyCaller.pc : MemcpyCaller → BitVec 64
  | .retryKey => 0x40194a
  | .retrySig => 0x401bed
  | .retryMessage => 0x401c08
  | .boot => 0x401f30
  | .derive => 0x40267c
  | .attest => 0x402d35
  | .session => 0x40309a
  | .loadKey => 0x40342c
  | .loadSig => 0x403444
  | .tstr => 0x4063f0
  | .bstr => 0x406560

def MemcpyCaller.length : MemcpyCaller → Nat
  | .loadKey | .loadSig => 3 | _ => 6

def MemcpyCaller.object : MemcpyCaller → ObjectBound
  | .session => ⟨⟨.constant 0x44e040,0⟩,0x1066e8⟩
  | _ => ⟨⟨.phase,0⟩,0x5f8⟩

def MemcpyCaller.base : MemcpyCaller → Nat
  | .session => 0x44e040 | _ => Control.phaseSP

def MemcpyCaller.alt (c : MemcpyCaller) : PointerAlternative :=
  ⟨some (c.pc.toNat,c.pc.toNat+c.length),c.object⟩

/-- The two string encoders call memcpy with a destination and a count
inside the dispatcher phase object. -/
def EncoderCopyInputs : Prop :=
  ∀ {h s w i u es v}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    (s.RIP = 0x4063f0 ∨ s.RIP = 0x406560) → Engine.step P s (.run i) = .next u es →
    Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v →
    Solo pid1 s ∧ Control.phaseSP ≤ (s.regValue .rdi).toNat ∧
      (s.regValue .rdi).toNat + (s.regValue .rdx).toNat ≤ Control.phaseSP + 0x5f8

private theorem MemcpyCaller.inputs (c : MemcpyCaller) (encoder : EncoderCopyInputs)
    {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP = c.pc) (step : Engine.step P s (.run i) = .next u es)
    (post : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) : Solo pid1 s ∧ c.base ≤ (s.regValue .rdi).toNat ∧
      (s.regValue .rdi).toNat + (s.regValue .rdx).toNat ≤ c.base + c.object.capacity := by
  cases c with
  | retryKey =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args40194a inv src active pc
    have archived := src.extra.pid1Frames.2.2.2.2.1 active (by
      change (gateTable s.RIP.toNat).isSome = true
      rw [pc]; decide +kernel)
    have ip : (ThreadContext.capture s).RIP = 0x40194a := pc
    have r12 : s.regValue .r12 = 0x447ac8 :=
      (retryRegisters_of_table (by rw [ip]; decide +kernel) archived).2.2.1
    rw [dest,r12,count]; decide
  | retrySig =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args401bed inv src active pc
    rw [dest,count]; decide
  | retryMessage =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args401c08 inv src active pc
    rw [dest,count]; decide
  | boot =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args401f30 inv src active pc
    rw [dest,count]; decide
  | derive =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args40267c inv src active pc
    rw [dest,count]; decide
  | attest =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args402d35 inv src active pc
    rw [dest,count]; decide
  | session =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := sessionCopyArguments inv src active pc
    rw [dest]
    change 0x44e040 ≤ 0x5510e9 ∧ 0x5510e9 + _ ≤ 0x44e040 + 0x1066e8
    omega
  | loadKey =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := loadCopyArguments inv src active pc
    rw [dest,count]; decide
  | loadSig =>
    refine ⟨dispatcher_solo inv.endpoint active (by rw [pc]; decide), ?_⟩
    obtain ⟨dest,count⟩ := args403444 inv src active pc
    rw [dest,count]; decide
  | tstr =>
    exact encoder inv src active (.inl pc) step post
  | bstr =>
    exact encoder inv src active (.inr pc) step post

private theorem enterCopy (c : MemcpyCaller) (encoder : EncoderCopyInputs)
    {h s w i u es v} (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP = c.pc) (step : Engine.step P s (.run i) = .next u es)
    (post : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    Solo pid1 u ∧ u.RIP = 0x4067f0 ∧ c.base ≤ (u.regValue .rdi).toNat ∧
      (u.regValue .rdi).toNat + (u.regValue .rdx).toNat ≤ c.base + c.object.capacity := by
  have spec : StepSpec c.pc (.ord (.callPush c.length) (.callIndirect 0x4067f0)) := by
    cases c
    · exact F4011a0P02.step40194a
    · exact F4011a0P02.step401bed
    · exact F4011a0P02.step401c08
    · exact F4011a0P03.step401f30
    · exact F4011a0P04.step40267c
    · exact F4011a0P06.step402d35
    · exact F4011a0P07.step40309a
    · exact SpecialRows.step40342c
    · exact SpecialRows.step403444
    · exact F4063b0.step4063f0
    · exact F406520.step406560
  obtain ⟨row,_,atRow,_⟩ := gateCallSite_of_length (pc := s.RIP) (n := c.length)
    (by rw [pc]; cases c <;> decide +kernel)
  have m := inv.endpoint.refined.machine
  have regsDI : u.regValue .rdi = s.regValue .rdi := row.register m active atRow step 7 (by decide)
  have regsDX : u.regValue .rdx = s.regValue .rdx := row.register m active atRow step 2 (by decide)
  obtain ⟨solo,lower,upper⟩ := c.inputs encoder inv src active pc step post
  rw [regsDI,regsDX]
  exact ⟨solo.of_tables (row.push m active atRow step).2.2.1,(spec inv active pc step).2.2.1,lower,upper⟩

/-- Recover the actual invocation from the live stack and bound all three REP sites,
both before a step and after a frame-preserving instruction enters the site. -/
theorem memcpyExtentAtHead (c : MemcpyCaller) (encoder : EncoderCopyInputs) {h s w f}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h)[0]? = some f) (caller : f.edge.before.RIP = c.pc) :
    (∀ (p : MemcpyPart), s.RIP = p.pc → c.base ≤ (s.regValue .rdi).toNat ∧
      (s.regValue .rdi).toNat + p.width * (s.regValue .rcx).toNat ≤ c.base + c.object.capacity) ∧
    (∀ {i u es}, gateKeepsFrames s.RIP.toNat = true → Engine.step P s (.run i) = .next u es →
      ∀ (p : MemcpyPart), u.RIP = p.pc → c.base ≤ (u.regValue .rdi).toNat ∧
        (u.regValue .rdi).toNat + p.width * (u.regValue .rcx).toNat ≤ c.base + c.object.capacity) := by
  cases stack : callStack h with
  | nil => rw [stack] at head; cases head
  | cons g older =>
    rw [stack,List.getElem?_cons_zero,Option.some.injEq] at head
    subst g
    obtain ⟨pre,body,split,_,_,interval⟩ := callStack_interval (above := []) stack
    obtain ⟨v,archived⟩ := inv.prefix pre.length f.edge (by simp [split])
    have prior : Invariant installed pre f.edge.before v := by simpa [split] using archived
    obtain ⟨_,i,dec,active,_,_⟩ := callStack_origin (show f ∈ callStack h from stack ▸ List.mem_cons_self)
    have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
    obtain ⟨step,path⟩ := last_segment full.reached
    rw [dec] at step
    obtain ⟨vPost,after⟩ := Receive.attest_after_edge full
    have eq : (⟨f.edge.before,.run i,f.edge.after,f.edge.events⟩ : Edge) = f.edge := by rw [← dec]
    obtain ⟨solo,entry,lower,upper⟩ := enterCopy c encoder prior (Sub.Kept.src_prefix src split) active caller step (eq ▸ after)
    have hist : Invariant installed ((pre ++ [f.edge]) ++ body) s w := by
      simpa only [List.append_assoc,List.singleton_append] using full
    have low : 0x408000 ≤ c.base := by cases c <;> decide
    have high : c.base + c.object.capacity ≤ 0x554728 := by cases c <;> decide
    exact ⟨memcpyInvocationExtent low high solo entry lower upper interval path hist,
      fun keep run => memcpyInvocationExtentAfter low high solo entry lower upper interval path hist keep run⟩

def SharedRep.ofCopy : MemcpyPart → SharedRep
  | .lead => .copyLead | .words => .copyWords | .tail => .copyTail

def memcpyCallers : List MemcpyCaller :=
  [.retryKey,.retrySig,.retryMessage,.boot,.derive,.attest,.session,.loadKey,.loadSig,.tstr,.bstr]

theorem copyAlternatives (p : MemcpyPart) :
    (SharedRep.ofCopy p).site.alternatives = memcpyCallers.map MemcpyCaller.alt := by cases p <;> rfl

theorem memcpySelfTransfer (p : MemcpyPart) (encoder : EncoderCopyInputs) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (active : Control.selected s)
    (pc : s.RIP = p.pc) (same : u.RIP = s.RIP) (table : HoldsAt gateTable h s (ThreadContext.capture s))
    (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have ip : (SharedRep.ofCopy p).pc = p.pc := by cases p <;> rfl
  have width : (SharedRep.ofCopy p).width = p.width := by cases p <;> rfl
  apply sharedRepStep (SharedRep.ofCopy p) inv src active (pc.trans ip.symm) same table step
  intro alt listed guards
  rw [copyAlternatives] at listed
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp listed
  obtain ⟨f,_,head,caller,_,_⟩ := returnGuard_iff.mp (guards (c.pc.toNat,c.pc.toNat+c.length) (by simp [MemcpyCaller.alt]))
  obtain ⟨lower,upper⟩ := (memcpyExtentAtHead c encoder inv src head (BitVec.eq_of_toNat_eq caller)).1 p pc
  have start : c.alt.object.start.At h c.base := by cases c <;> exact ⟨_,rfl,rfl⟩
  exact ⟨c.base,start,by cases c <;> decide,lower,width ▸ upper⟩

end ProvableZdr.Gate.Proof.Pid1Prov
