import ProvableZdr.Gate.Contracts.CallSetup.MemcpyFrameInterval
import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderStr

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CryptoBridge
open Census Census.Prov CallSetup

def retryMemcpyContinuations : List (BitVec 64) := [0x401950, 0x401bf3, 0x401c0e]

private def retryMemcpyCallers : List (BitVec 64) := [0x40194a, 0x401bed, 0x401c08]

private theorem retryMemcpyPrevious :
    previousStart 0x401950 = some 0x40194a ∧ previousStart 0x401bf3 = some 0x401bed ∧
      previousStart 0x401c0e = some 0x401c08 := by decide +kernel

private theorem retryMemcpyCaller {pc call : BitVec 64} (cont : pc ∈ retryMemcpyContinuations)
    (source : previousStart pc.toNat = some call.toNat) : call ∈ retryMemcpyCallers := by
  have identifies {p : BitVec 64} (ok : previousStart pc.toNat = some p.toNat)
      (member : p ∈ retryMemcpyCallers) : call ∈ retryMemcpyCallers := by
    have eq : call = p := BitVec.toNat_inj.mp (Option.some.inj (source.symm.trans ok))
    exact eq.symm ▸ member
  simp only [retryMemcpyContinuations, List.mem_cons, List.not_mem_nil, or_false] at cont
  rcases cont with rfl | rfl | rfl
  · exact identifies (p := 0x40194a) retryMemcpyPrevious.1 (by decide)
  · exact identifies (p := 0x401bed) retryMemcpyPrevious.2.1 (by decide)
  · exact identifies (p := 0x401c08) retryMemcpyPrevious.2.2 (by decide)

private theorem retryMemcpyEntry {pre s w i u es} (inv : Invariant installed pre s w)
    (active : Control.selected s) (caller : s.RIP ∈ retryMemcpyCallers)
    (rsp : s.regValue .rsp = 0x4479d0) (step : Engine.step P s (.run i) = .next u es) :
    Solo pid1 u ∧ u.RIP = 0x4067f0 ∧
      ∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r := by
  have childCheck : retryMemcpyCallers.all (fun p => decide (¬ ChildWindow p.toNat)) = true := by
    decide +kernel
  have solo := dispatcher_solo inv.endpoint active
    (of_decide_eq_true (List.all_eq_true.mp childCheck _ caller))
  have room : (s.regValue .rsp - 8).toNat + 8 ≤ 2 ^ 64 := by rw [rsp]; decide
  have enters {pc} (spec : StepSpec pc (.ord (.callPush 6) (.callIndirect 0x4067f0)))
      (atPC : s.RIP = pc) (len : gateCallLength pc.toNat = some 6) :
      Solo pid1 u ∧ u.RIP = 0x4067f0 ∧
        ∀ r : Syntax.Reg, r ≠ .rsp → u.regValue r = s.regValue r := by
    obtain ⟨tables, entry, _, _, regs, _⟩ :=
      AttestEnc.gate_call_rip_mem spec inv active atPC len step room
    exact ⟨solo.of_tables tables, entry, regs⟩
  simp only [retryMemcpyCallers, List.mem_cons, List.not_mem_nil, or_false] at caller
  rcases caller with atPC | atPC | atPC
  · exact enters F4011a0P02.step40194a atPC (by decide +kernel)
  · exact enters F4011a0P02.step401bed atPC (by decide +kernel)
  · exact enters F4011a0P02.step401c08 atPC (by decide +kernel)

/-- The three retry-loop memcpy callers regain their stack and draw registers at the RET. -/
theorem retryMemcpyRetStep {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (live : LiveFrames h s) (aligned : RetAlignedAt h s)
    (ret : Pid1Phase.RetSuccessor s) (cont : u.RIP ∈ retryMemcpyContinuations)
    (arch : TableArchive gateTable h)
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  obtain ⟨lo, hi, opcode⟩ := ret
  obtain ⟨_, _, ext, kept⟩ := AttestEnc.gate_ret_all inv.endpoint.refined.machine on lo hi opcode run
  have active : Control.selected u := by simpa only [Control.selected, ext] using on
  obtain ⟨f, older, head, top⟩ := aligned lo hi opcode
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have arrived : parentAt u u.RIP := ⟨_, Control.activeContext active.1 active.2, rfl⟩
  obtain ⟨pre, body, _, _, split, _, interval, prior, decision, callerActive, _, previous, _, _, _, sp⟩ :=
    ret_origin_of_slot inv on lo hi opcode run arrived head (live f member) top
  have caller := retryMemcpyCaller cont previous
  have assessed : retryMemcpyCallers.all
      (fun p => decide (p.toNat ∈ retryBody ∧ ReleasePC.reached p.toNat = true)) = true := by
    decide +kernel
  have atCall := of_decide_eq_true (List.all_eq_true.mp assessed _ caller)
  have callRow := retryRegisters_of_table (ctx := ThreadContext.capture f.edge.before) atCall.1
    (arch (pre := pre) (tail := body) split callerActive atCall.2)
  have full : Invariant installed (pre ++ f.edge :: body) s w := split ▸ inv
  obtain ⟨callRun, path⟩ := last_segment full.reached
  rw [decision] at callRun
  obtain ⟨solo, entry, pushed⟩ := retryMemcpyEntry prior callerActive caller callRow.1 callRun
  have inFrame : Invariant installed ((pre ++ [f.edge]) ++ body) s w := by
    simpa only [List.append_assoc, List.singleton_append] using full
  have stable := (memcpyCalleeFrameInterval solo entry interval path inFrame).1
  have bp : s.regValue .rbp = f.edge.after.regValue .rbp := stable 5 (by decide)
  have r12 : s.regValue .r12 = f.edge.after.regValue .r12 := stable 12 (by decide)
  have r13 : s.regValue .r13 = f.edge.after.regValue .r13 := stable 13 (by decide)
  have exitChecked : retryMemcpyContinuations.all
      (fun p => decide (ReleasePC.reached p.toNat = true ∧ p.toNat ∈ retryBody ∧ p.toNat ≠ 0x401453)) = true := by
    decide +kernel
  obtain ⟨reached, retry, ordinary⟩ := of_decide_eq_true (List.all_eq_true.mp exitChecked _ cont)
  exact drawLanding reached retry ordinary
    ⟨sp.trans callRow.1,
      (kept .rbp (by decide)).trans (bp.trans ((pushed .rbp (by decide)).trans callRow.2.1)),
      (kept .r12 (by decide)).trans (r12.trans ((pushed .r12 (by decide)).trans callRow.2.2.1)),
      (kept .r13 (by decide)).trans (r13.trans ((pushed .r13 (by decide)).trans callRow.2.2.2))⟩

end ProvableZdr.Gate.Proof.Pid1Prov
