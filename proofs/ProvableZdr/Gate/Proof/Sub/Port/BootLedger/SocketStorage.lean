import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.BeforeFork
import ProvableZdr.Gate.Proof.Sub.Kept.Row
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketStorageStep
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketCreate
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOpen
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketPipe
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketProcess

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.KernelStop Extra.KernelStop.Pid1SocketFiles

/-- The last descriptor of a socket is its sole reference at a pre-fork close. -/
theorem soleBeforeFork {h s w} (inv : Invariant installed h s w) (nf : AttemptPriorForksFail h)
    (stored : BootStorage s.external) (call : KernelData.PendingSyscall s.external pid1) :
    SoleAtClose s call := by
  intro id file sid fd old tag unique
  have single := stored
  obtain ⟨_,actor,_⟩ := pendingSyscall_lookup call
  have tableAt := fd
  simp only [slot,actor,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at tableAt
  obtain ⟨table,hit,_⟩ := tableAt
  have domain := inv.endpoint.refined.lifetime.domain
  rw [noChild_before_fork nf] at domain
  exact scan call domain (fun key t was => (single _ t was).trans (single _ _ hit).symm)
    id file sid fd old tag unique

private theorem socketsStep {h s w d u es} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s) (target : MachineInv u) (nf : AttemptPriorForksFail h)
    (stored : BootStorage s.external) (prior : Holds s.external)
    (step : Engine.step P s d = .next u es) : Holds u.external := by
  have mi := parts.machine
  apply step_of_reply prior mi target step
  rintro answers rfl
  cases KernelFrame.reply mi step with
  | exit r cur row phase raw done_ frame _ _ _ _ noRestore =>
    exact completed (Pid1SocketFiles.exit prior mi cur row phase raw)
      (frame.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)) noRestore.1 done_
  | start _ found ph => exact (parts.prefixData.noStarting _ _ _ _ found ph).elim
  | @syscall tid c r _ raw done_ _ _ ready noRestore =>
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup c
    have domain := inv.endpoint.refined.lifetime.domain
    rw [noChild_before_fork nf] at domain
    have only := domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))
    obtain rfl := only.resolve_right nofun
    apply completed _ ready noRestore done_
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
    let n := (Engine.syscallNumber c.entry.context).toNat
    have casesN : ∀ j ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318],
        (j ∈ KernelFrame.descriptorMemoryCalls ∨ j ∈ [0,1,19,20] ∨ j ∈ [8,9,42,61,62,230]) ∨
          j = 2 ∨ j = 3 ∨ j = 41 ∨ j = 57 ∨ j = 293 := by decide
    rcases casesN n regs.1.allowed with rest | op | cl | sk | fk | pp
    · exact ordinary inv mi prior c rest raw
    · exact open_call prior mi ((show Engine.syscallNumber c.entry.context = 2 from BitVec.eq_of_toNat_eq op) ▸ raw)
    · have nr : Engine.syscallNumber c.entry.context = 3 := BitVec.eq_of_toNat_eq cl
      exact close prior mi parts.stop.files c (fun _ => soleBeforeFork inv nf stored c) (nr ▸ raw)
    · have nr : Engine.syscallNumber c.entry.context = 41 := BitVec.eq_of_toNat_eq sk
      exact socket mi prior c nr (nr ▸ raw)
    · exact fork prior mi c (BitVec.eq_of_toNat_eq fk) raw
    · exact pipe prior mi.pid1.noKvm ((show Engine.syscallNumber c.entry.context = 293 from BitVec.eq_of_toNat_eq pp) ▸ raw)

/-- Before the first positive fork the only file table belongs to init, and every open socket
still has a descriptor in init's table. -/
theorem socketStorageBeforeFork {h s w} (inv : Invariant installed h s w)
    (parts : Sub.Kept.Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Sub.Kept.Parts pre x.before)
    (nf : AttemptPriorForksFail h) : BootStorage s.external ∧ Holds s.external := by
  induction inv.reached generalizing w with
  | boot _ loaded => exact ⟨BootStorage.boot loaded, Pid1SocketFiles.boot loaded⟩
  | @snoc pre t d u es _ step ih =>
    let x : Edge := ⟨t,d,u,es⟩
    obtain ⟨p,arch⟩ := inv.prefix pre.length x (by simp [x])
    have before : Invariant installed pre t p := by simpa [x] using arch
    have src := past (pre := pre) (x := x) (tail := []) rfl
    have earlier : ∀ {front y tail}, pre = front ++ y :: tail → Sub.Kept.Parts front y.before := by
      intro front y tail split
      exact past (pre := front) (x := y) (tail := tail ++ [x]) (by simp [split,x])
    have nf0 : AttemptPriorForksFail pre := fun e mem => nf e (List.mem_append_left _ mem)
    have old := ih before src (fun eq => earlier eq) nf0
    exact ⟨BootStorage.step before src.machine src.prefixData.noStarting inv (fun _ => old.1) step nf,
      socketsStep before src parts.machine nf0 old.1 old.2 step⟩

end ProvableZdr.Gate.Proof.Boot
