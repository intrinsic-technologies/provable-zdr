import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.PhaseSessionMachine
import ProvableZdr.Gate.Contracts.CallSetup.PhaseJoin

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser CallSetup

/-- Static transfer checks for a path, with a separately measured predecessor
when the nearest instruction in address order jumps away from the path. -/
def SealTraceRows (path : InstructionPath) (adjacent : Fin path.steps → Nat) : Prop :=
  ∀ j : Fin path.steps, let a := (path.pc j.val).toNat
                        let b := (path.pc (j.val+1)).toNat
                        0x400000 < b ∧ b < 0x407000 ∧ b ∉ ReleasePC.repeatString ∧
                          b ∉ indirectTargets ∧ savedContinuation b = false ∧
                          !(ReleasePC.cryptoCalls.any fun row => row.2.2 == b) = true ∧
                          (gateDirectSources b).all (· == a) = true ∧ previousStart b = some (adjacent j)

theorem seal_trace_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (path : InstructionPath) (adjacent : Fin path.steps → Nat) (rows : SealTraceRows path adjacent)
    (fall : ∀ (j : Fin path.steps) {h s w i u es}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat = adjacent j → Engine.step P s (.run i) = .next u es →
      parentAt u (path.pc (j.val+1)) → s.RIP = path.pc j.val) : NoExceptionalIncoming path := by
  rintro h s w inv ⟨pre,e,rest,v,rfl,src,j,arrived,absent⟩
  apply absent
  obtain ⟨lo,hi,rep,ind,saved,foreign,direct,prev⟩ := rows j
  have step := (last_segment (e := e) inv.reached).1
  cases rec : parentInstruction e with
  | none => exact .inl ⟨rec,parentAt_of_peer src (machine src) step rec arrived saved⟩
  | some ip =>
    obtain ⟨i,chosen,on,atIP⟩ := parentInstruction_source rec
    have previous := recorded_relative_arrival coverage inv lo hi rep ind saved
      (by simpa using foreign) e (List.mem_append_right _ List.mem_cons_self) arrived rec
    have addr : ip = path.pc j.val := by
      rcases previous with adjacentPC | branch
      · exact atIP.symm.trans (fall j src on ((congrArg BitVec.toNat atIP).trans
          (Option.some.inj (adjacentPC.symm.trans prev))) (chosen ▸ step) arrived)
      · exact BitVec.toNat_inj.mp (beq_iff_eq.mp (List.all_eq_true.mp direct _ branch))
    exact .inr ⟨rec.trans (congrArg some addr),_,Control.activeContext on.1 on.2,atIP.trans addr⟩

/-- `CallSetup.recorded_relative_arrival` from the history's own transfer classifications. -/
theorem seal_relative_arrival_on {h z w} {target : BitVec 64} (transfers : PriorTransfers h)
    (inv : Invariant installed h z w) (lo : 0x400000 < target.toNat) (hi : target.toNat < 0x407000)
    (single : target.toNat ∉ ReleasePC.repeatString) (table : target.toNat ∉ indirectTargets)
    (saved : savedContinuation target.toNat = false)
    (crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ target.toNat)
    (e : Edge) (member : e ∈ h) (arrived : parentAt e.after target)
    {pc} (record : parentInstruction e = some pc) :
    previousStart target.toNat = some pc.toNat ∨ pc.toNat ∈ gateDirectSources target.toNat := by
  obtain ⟨pre,post,rfl,_⟩ := List.eq_append_cons_of_mem member
  have step := (last_segment (e := e) inv.reached).1
  have classified : GateTransferAt pre e := transfers (pre := pre) (e := e) (post := post) rfl
  obtain ⟨i,run,sel,ip⟩ := parentInstruction_source record
  cases e with
  | mk s d u es =>
    change d = .run i at run
    subst d
    by_cases live : Control.LiveCrypto pre s
    · rcases live_gate_arrival live step arrived (Nat.le_of_lt lo) hi with same | ⟨_,_,_,_,_,call⟩
      · rw [same.1] at record; contradiction
      · exact (crypto _ call.call rfl).elim
    have transfer := classified live (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) lo hi arrived
    cases transfer with
    | idle quiet _ => rw [quiet] at record; contradiction
    | next before ran _ adjacent =>
      exact .inl ((Option.some.inj (ran.symm.trans record)) ▸ adjacent)
    | direct low high branch =>
      exact .inr (ip ▸ relative_source_listed low high (Nat.le_of_lt lo) hi branch)
    | repeated site => exact (single site).elim
    | indirect site => exact (table site).elim
    | continuation word => exact Bool.noConfusion (word.symm.trans saved)

/-- `seal_trace_incoming` at one history, from its own transfers and earlier machine invariants. -/
theorem seal_trace_incoming_on (path : InstructionPath) (adjacent : Fin path.steps → Nat)
    (rows : SealTraceRows path adjacent)
    (fall : ∀ (j : Fin path.steps) {h s w i u es}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat = adjacent j → Engine.step P s (.run i) = .next u es →
      parentAt u (path.pc (j.val+1)) → s.RIP = path.pc j.val)
    {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h path := by
  rintro ⟨pre,e,rest,v,rfl,src,j,arrived,absent⟩
  apply absent
  obtain ⟨lo,hi,rep,ind,saved,foreign,direct,prev⟩ := rows j
  have step := (last_segment (e := e) inv.reached).1
  cases rec : parentInstruction e with
  | none =>
    exact .inl ⟨rec,parentAt_of_peer src (machine e (List.mem_append_right _ List.mem_cons_self))
      step rec arrived saved⟩
  | some ip =>
    obtain ⟨i,chosen,on,atIP⟩ := parentInstruction_source rec
    have previous := seal_relative_arrival_on transfers inv lo hi rep ind saved
      (by simpa using foreign) e (List.mem_append_right _ List.mem_cons_self) arrived rec
    have addr : ip = path.pc j.val := by
      rcases previous with adjacentPC | branch
      · exact atIP.symm.trans (fall j src on ((congrArg BitVec.toNat atIP).trans
          (Option.some.inj (adjacentPC.symm.trans prev))) (chosen ▸ step) arrived)
      · exact BitVec.toNat_inj.mp (beq_iff_eq.mp (List.all_eq_true.mp direct _ branch))
    exact .inr ⟨rec.trans (congrArg some addr),_,Control.activeContext on.1 on.2,atIP.trans addr⟩

end ProvableZdr.Gate.Proof
