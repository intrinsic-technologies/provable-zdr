import ProvableZdr.Gate.Proof.Sub.PostForkRows.SetupBack

namespace ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Machine
open Kept CallSetup Census Pid1Prov Pid1FdSources Contracts.Reply

/-- The five calls that can set the preparation flag before the deadline sample. -/
inductive PrepCall where
  | inputPipe | outputPipe | statusPipe | inputWrite | inputClose

namespace PrepCall

def caller : PrepCall → Nat
  | .inputPipe => 0x402c16
  | .outputPipe => 0x402c2e
  | .statusPipe => 0x402c3f
  | .inputWrite => 0x403379
  | .inputClose => 0x403409

private def first : PrepCall → Nat
  | .inputWrite => 0x400160
  | .inputClose => 0x400220
  | _ => 0x400100

private def lastMove : PrepCall → Nat
  | .inputWrite => 0x400169
  | .inputClose => 0x40022d
  | _ => 0x400110

def issue : PrepCall → Nat
  | .inputWrite => 0x40016e
  | .inputClose => 0x400232
  | _ => 0x400115

def number : PrepCall → Nat
  | .inputWrite => 1
  | .inputClose => 3
  | _ => 293

set_option maxRecDepth 100000 in
private theorem wrapperClosed (k : PrepCall) :
    (wrapperBefore k.caller k.first k.lastMove).closed = true := by
  cases k <;> kept_closed wrapperBefore

theorem callerStack (k : PrepCall) {h s w f} (inv : Invariant installed h s w)
    (top : (callStack h).head? = some f) (cont : f.continuation.toNat = k.caller + 5) :
    [k.caller] <+: callSites h := by
  obtain ⟨rest,st⟩ := List.head?_eq_some_iff.mp top
  have ip := caller_of_ret inv (f := f) (st ▸ List.mem_cons_self) cont (pc := k.caller)
    (by cases k <;> decide +kernel)
  simp [callSites,st,ip]

/-- A pending or blocked setup call retains the flag from its measured CALL. -/
theorem saved (k : PrepCall) (atCall : AtPC k.caller) {h s w en} (inv : Invariant installed h s w)
    (held : SavedEntry s en) (ip : (savedIssueContext en).RIP.toNat = k.issue)
    (stack : [k.caller] <+: callSites h) : ActiveSetupPassed h := by
  apply savedFrom inv held
  intro pre t v prior on pc back
  exact inWrapper (lo := k.first) (hi := k.lastMove) prior on ((congrArg BitVec.toNat pc).trans ip)
    (back ▸ stack) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel) (by cases k <;> decide) (wrapperClosed k)
    (by cases k <;> decide +kernel) atCall

/-- A successful completed operation retains the flag which held at the caller. -/
theorem atReturn (k : PrepCall) (atCall : AtPC k.caller) {h s w f} (inv : Invariant installed h s w)
    (on : Control.selected s) (ip : s.RIP.toNat = k.issue + 2) (top : (callStack h).head? = some f)
    (cont : f.continuation.toNat = k.caller + 5) (ok : GoodResult k.number (s.regValue .rax).toInt) :
    ActiveSetupPassed h := by
  have stack := k.callerStack inv top cont
  apply returned inv on (ip ▸ (by cases k <;> decide +kernel))
  · intro pre t v en prior held before back
    apply k.saved atCall prior held (by omega) (back ▸ stack)
  · intro z mem row
    have correct : ∀ z ∈ Coverage.syscallRows, z.1 + 2 = k.issue + 2 → z.2 = k.number := by
      cases k <;> decide +kernel
    rwa [correct z mem (row.trans ip)]

end PrepCall

theorem clear_of_closeCall (atCall : AtPC 0x403409) : ClearSetupAtRead := by
  apply clear_of_pending_close
  intro h s w f input fd inv top cont close
  obtain ⟨c,_,_,_,ret,_,_⟩ := close.call
  obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task c
  apply PrepCall.inputClose.saved atCall inv (en := c.entry) ⟨_,found,Or.inl phase⟩
  · change (c.entry.returnPoint.rip - 2).toNat = 0x400232
    rw [ret]; decide
  · exact PrepCall.inputClose.callerStack inv top (by rw [cont]; rfl)

end ProvableZdr.Gate.Proof.Sub.PostForkRows.Setup
