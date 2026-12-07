import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Kept.Origin
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open CallSetup Census.Prov Sub.Kept Launch CryptoBridge

def pipePC (pc : Nat) : Bool := pipeRow.live.any (·.has pc)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem storesChecked : WriteCensus.All.allEntries.all (fun row =>
    !pipePC row.1.toNat || LibStores.repStorePCs.contains row.1.toNat ||
      row.1.toNat == 0x402c02 || writeOK launchRow row.1.toNat row.2) = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  kept_spans

theorem pipeRunBytes {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (real : ReleasePC.reached s.RIP.toNat = true)
    (ip : pipePC s.RIP.toNat = true) (run : Engine.step P s (.run i) = .next u es) : RequestBytes u s := by
  intro a lo hi
  by_cases rep : s.RIP.toNat ∈ LibStores.repStorePCs
  · apply LibStores.rep_keepsS _ rep inv src sel rfl run a
    unfold LibStores.RepClear
    omega
  by_cases mov : s.RIP.toNat = 0x402c02
  · have pc : s.RIP = 0x402c02 := BitVec.eq_of_toNat_eq mov
    have rb := (Pid1Prov.prepStoreInputs_of_table (Pid1Prov.prepInv_of_source inv src) sel).session (by simp [mov])
    apply (WriteCensus.W4011a0P06.write402c02 inv sel pc run).1
    rintro ⟨j,b,eq⟩
    change a = (s.regValue .rbx + 0x1030b1 + BitVec.ofNat 64 j).toNat at eq
    rw [rb] at eq
    have const : (0x44e040 + 0x1030b1 : BitVec 64) = 0x5510f1 := rfl
    rw [const, add_toNat_of_lt] at eq <;> simp at * <;> omega
  · apply own_bytes_of_ok (r := launchRow) inv (parts_of_src src) (past_of_src src) sel real _ run a
      ⟨_,List.mem_cons_self,lo,hi⟩
    intro wk mem
    have check := List.all_eq_true.mp storesChecked _ mem
    simpa [ip,rep,mov] using check

private def requestByte (a : Nat) := 0x4510c8 ≤ a ∧ a < 0x4514c8

private theorem pendingFrame {h s w d u w' es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (mi : MachineInv u)
    (which : Pipe2Which) (pend : PendingPipe2 which.fildes which.retPC s)
    (step : Engine.step P s d = .next u es) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).active = (monAt installed h).active ∧ RequestBytes u s := by
  obtain ⟨c,saved,nr,arg,_⟩ := pend.call
  obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
  by_cases reply : ∃ ans, d = .reply ans
  · obtain ⟨ans,rfl⟩ := reply
    obtain ⟨_,_,_,_,_,_,_,_,keys,j,q,before,_,_,after,_⟩ :=
      pipe2_reply_step inv src.machine next mi which.fildes_cases pend step
    have prefixData := src.extra.prefixData src.machine
    have disjoint : AvoidRel.SyscallWriteDisjoint requestByte s.external (Engine.syscallNumber c.entry.context)
        (Engine.syscallArguments c.entry.context) := by
      rw [nr]
      change ∀ j < 8, ¬ requestByte ((Engine.syscallArguments c.entry.context).arg1.toNat+j)
      rw [arg]
      cases which <;> intro j small <;> simp [requestByte,Pipe2Which.fildes] <;> omega
    obtain ⟨rel,_⟩ := avoidRel_nonPid1Run (Q := requestByte) prefixData src.extra.noKvmDevice src.machine
      (fun _ eq => by cases eq)
      (fun _ c' _ _ hc => by cases Option.some.inj (saved.symm.trans hc); exact disjoint)
      (fun _ _ _ _ eq => by cases eq) step
    exact ⟨(monAt_starting_invariants next.endpoint.monitor after).2.1.trans
        (monAt_starting_invariants inv.endpoint.monitor before).2.1.symm,
      fun a lo hi => rel.bytes prefixData a (by unfold Pid1BssAddress; omega) ⟨lo,hi⟩⟩
  · obtain ⟨view,nc,_⟩ := pending_nonreply_silent_prep src.machine c.selected found phase pend.zombies
      (fun ans eq => reply ⟨ans,eq⟩) step
    exact ⟨congrArg (·.active) (monAt_snoc_silent nc (nsm_silent view.nsm) next.endpoint.monitor),
      fun a _ _ => view.gateByte a⟩

private def PipePosition (s : KernelState) : Prop :=
  ReleasePC.reached s.RIP.toNat = true ∧ pipePC s.RIP.toNat = true

private theorem positionOfList {s : KernelState} {pcs : List (BitVec 64)} (pos : s.RIP ∈ pcs)
    (checked : pcs.all (fun p => ReleasePC.reached p.toNat && pipePC p.toNat) = true) : PipePosition s := by
  simpa [PipePosition] using List.all_eq_true.mp checked _ pos

private theorem memsetPosition {s : KernelState} {dst count} (st : MemsetStage dst count s) : PipePosition s := by
  unfold PipePosition
  cases st <;> first
    | (rename_i pc _ _ _; rw [pc]; decide +kernel)
    | (rename_i pc _ _; rw [pc]; decide +kernel)
    | (rename_i pc _; rw [pc]; decide +kernel)
    | (rename_i pc; rw [pc]; decide +kernel)

theorem soloFrame {h s w d u w' es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (solo : Solo pid1 s)
    (pos : ReleasePC.reached s.RIP.toNat = true ∧ pipePC s.RIP.toNat = true)
    (step : Engine.step P s d = .next u es) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).active = (monAt installed h).active ∧ RequestBytes u s := by
  by_cases ran : ∃ j, d = .run j
  · obtain ⟨j,rfl⟩ := ran
    exact ⟨congrArg (·.active) (pid1_run_noEmission (h := h) src.machine solo.current step).2.2.2.2,
      pipeRunBytes inv src (selected_of_solo_prep solo) pos.1 pos.2 step⟩
  · obtain ⟨view,nc,_⟩ := nonrun_solo_silent_prep src.machine solo (fun j eq => ran ⟨j,eq⟩) step
    exact ⟨congrArg (·.active) (monAt_snoc_silent nc (nsm_silent view.nsm) next.endpoint.monitor),
      fun a _ _ => view.gateByte a⟩

theorem pipeFrame {h s w d u w' es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (next : Invariant installed (h ++ [⟨s,d,u,es⟩]) u w') (mi : MachineInv u)
    (stage : PipeStage h s) (step : Engine.step P s d = .next u es) :
    (monAt installed (h ++ [⟨s,d,u,es⟩])).active = (monAt installed h).active ∧ RequestBytes u s := by
  have user := fun (solo : Solo pid1 s) (pos : PipePosition s) => soloFrame inv src next solo pos step
  cases stage with
  | prePipe1 solo _ pcs _ _ _ _ _ _ _ => exact user solo (positionOfList pcs (by decide +kernel))
  | inMemset1 solo _ ms _ _ _ _ _ | inMemset2 solo _ ms _ _ _ _ _ => exact user solo (memsetPosition ms)
  | inPipe2Pre _ solo _ st _ _ => exact user solo (positionOfList st.pc (by decide +kernel))
  | inPipe2Ret _ solo _ ip _ _ _ _ _ => exact user solo (by unfold PipePosition; rw [ip]; decide +kernel)
  | postPipe which solo _ _ _ _ st => cases which <;> exact user solo (positionOfList st.1 (by decide +kernel))
  | inPipe2Pending which _ pend _ => exact pendingFrame inv src next mi which pend step

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
