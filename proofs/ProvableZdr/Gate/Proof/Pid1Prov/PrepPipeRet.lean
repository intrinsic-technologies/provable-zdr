import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeReply
import ProvableZdr.Gate.Proof.Pid1Prov.PrepPipeSaved
import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseGuard
import ProvableZdr.Gate.Proof.Pid1Prov.IssuePipe
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs X86.UserProcess CallSetup Census Census.Prov CryptoBridge

/-- A PID-1 user instruction cannot leave PID 1 selected at any of the three
preparation wrapper RETs. The preceding two-byte instruction enters the kernel,
and no gate CALL has that instruction's fallthrough as its own continuation. -/
private theorem noRun_to_wrapperRet {h s w i u es} (inv : Invariant installed h s w) (extra : InvariantExtra h s)
    (on : Control.selected s) (ran : Engine.step P s (.run i) = .next u es)
    (next : Control.selected u) (dst : u.RIP.toNat ∈ [0x400117,0x400170,0x400234]) : False := by
  let target := u.RIP
  have arrived : parentAt u target := ⟨_,Control.activeContext next.1 next.2,rfl⟩
  have sites : ∀ n ∈ [0x400117,0x400170,0x400234], 0x400000 ≤ n ∧ n < 0x407000 ∧
      gateDirectSources n = [] ∧ n ∉ ReleasePC.repeatString ∧ n ∉ indirectTargets ∧
      (∀ r ∈ ReleasePC.cryptoCalls, r.2.2 ≠ n) ∧
      ∀ p ∈ (previousStart n).toList, p ∈ syscallPCs.map BitVec.toNat ∧ gateCallLength p = none := by decide +kernel
  obtain ⟨lo,hi,direct,rep,ind,crypto,prev⟩ := sites _ dst
  cases strict_run_census_at inv on ran (extra.stack.toSS.switch.bound on) with
  | syscall t entry found phase _ =>
    have user := next.2
    rw [found] at user
    simp [phase,Task.Phase.isUser] at user
  | ordinary row cases_ =>
    rcases cases_ with live | static | ret
    · rcases live_gate_arrival live ran arrived lo hi with idle | ⟨_,_,_,_,_,call⟩
      · have seen := idle.1
        simp [parentInstruction,on.1,on.2] at seen
      · exact crypto _ call.call rfl
    · rcases static with adj | ⟨srcLo,srcHi,branch⟩ | repeated | indirect
      · obtain ⟨ip,meas,same⟩ := List.mem_map.mp (prev s.RIP.toNat (by rw [adj]; exact List.mem_cons_self)).1
        have measured := measuredSyscall_pending inv on (BitVec.toNat_inj.mp same ▸ meas) ran
        obtain ⟨t,_,eq,_⟩ := measured
        have user := next.2
        rw [eq] at user
        simp [Syscall.pending,task?_setTask,Task.Phase.isUser] at user
      · have origin := relative_source_listed srcLo srcHi lo hi branch
        rw [direct] at origin
        cases origin
      · exact rep repeated
      · exact ind indirect
    · obtain ⟨f,older,stack,top⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
        ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra.stack.toSS inv on ret.1 ret.2.1 ret.2.2
      have member : f ∈ callStack h := stack ▸ List.mem_cons_self
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,adj,_⟩ := ret_origin_of_slot inv on ret.1 ret.2.1 ret.2.2 ran arrived
        stack (extra.liveFrames f member) top
      obtain ⟨_,_,_,_,_,len⟩ := callStack_origin member
      change previousStart u.RIP.toNat = some f.edge.before.RIP.toNat at adj
      rw [(prev f.edge.before.RIP.toNat (by rw [adj]; exact List.mem_cons_self)).2] at len
      cases len

/-- At the live pipe2 RET, R13 is the register of this same wrapper CALL.
Non-run decisions can intervene between issue, reply and RET. -/
theorem pipeReturnCaller_at_ret_of_table {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (stages : PreparationHistory h) (top : (callStack h).head? = some f)
    (cont : f.continuation.toNat ∈ [0x402c1b,0x402c33,0x402c44]) (on : Control.selected s)
    (atRet : s.RIP = 0x400117) : s.regValue .r13 = f.edge.before.regValue .r13 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot _ _ => simp [callStack] at top
  | @snoc h s d u es _ step ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨v,archive⟩ := inv.prefix h.length e (by simp [e])
    have prior : Invariant installed h s v := by simpa using archive
    obtain ⟨⟨mi,extra⟩,_⟩ := src.past (pre := h) (x := e) (tail := []) rfl
    have earlier : SourceFacts h s := ⟨mi,extra,fun {p x tail} cut =>
      src.past (pre := p) (tail := tail ++ [e]) (by simp [e,cut])⟩
    have chain : PreparationHistory h := fun {p x tail} cut => stages (pre := p) (tail := tail ++ [e]) (by simp [e,cut])
    have idle : parentInstruction e = none := by
      cases record : parentInstruction e with
      | none => rfl
      | some pc =>
        obtain ⟨i,decision,selected,_⟩ := parentInstruction_source record
        change d = .run i at decision
        exact (noRun_to_wrapperRet prior extra selected (decision ▸ step) on (by rw [atRet]; decide)).elim
    have head : (callStack h).head? = some f := by
      change (callStack (h ++ [e])).head? = some f at top
      rwa [callStack_snoc,Coverage.stackChange_of_peer idle] at top
    have silent (solo : Solo pid1 s) : SameProcessView s u := by
      apply (fun no => (Launch.nonrun_solo_silent_prep mi solo no step).1.view)
      intro i eq
      have selected := Launch.selected_of_solo_prep solo
      simp [e,parentInstruction,eq,selected.1,selected.2] at idle
    cases pipeFrameStage_of_table (stages (pre := h) (e := e) (tail := []) rfl) head cont with
    | before w _ solo st _ _ =>
      have pc := (congrArg (·.RIP) (silent solo).cpu).symm.trans atRet
      have mem := List.mem_map_of_mem (f := BitVec.toNat) st.pc
      rw [pc] at mem
      exact ((by decide : (0x400117 : Nat) ∉ _) mem).elim
    | returned solo pc _ _ =>
      exact (congrArg (fun t => t.regValue .r13) (silent solo).cpu).trans
        (ih prior earlier chain head (Launch.selected_of_solo_prep solo) pc)
    | pending which _ pend =>
      obtain ⟨call,saved,nr,a1,a2,back,_⟩ := pend.call
      obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
      by_cases reply : ∃ answers, d = .reply answers
      · obtain ⟨answers,rfl⟩ := reply
        have buf : (Engine.syscallArguments call.entry.context).arg1.toNat ∈ [0x451080,0x451088,0x451090] := by
          rw [a1]; cases which <;> decide
        obtain ⟨_,_,_,g,_,_,head',_,r13⟩ := savedPipeCaller_of_table prior earlier ⟨_,found,.inl phase⟩ back
        cases Option.some.inj (head'.symm.trans head)
        exact (prepPipeReply_of_table prior mi saved nr buf (a2 ▸ rfl) step).1.trans r13
      · obtain ⟨view,_,_⟩ := Launch.pending_nonreply_silent_prep mi call.selected found phase pend.zombies (fun a eq => reply ⟨a,eq⟩) step
        have user := on.2
        have found' : u.external.task? pid1 = some call.task := by simpa only [KernelData.task?,view.view.tasks] using found
        simp [found',phase,Task.Phase.isUser] at user

end ProvableZdr.Gate.Proof.Pid1Prov
