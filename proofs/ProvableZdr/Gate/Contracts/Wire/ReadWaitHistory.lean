import ProvableZdr.Gate.Contracts.Wire.ReadCallClassification

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls

/-- A decision outside PID 1's read handler keeps the entry and reason of
any suspended scalar read found in the successor. -/
def ReadWaitPeerFrame : Prop :=
  ∀ {h s w d u es t entry wait}, Invariant installed h s w → MachineInv s →
    siteAt h s = .readFrame → Engine.step P s d = .next u es →
    u.external.task? pid1 = some t → t.phase = .blocked entry wait →
    Engine.syscallNumber entry.context = 0 →
    (∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) →
    ∃ prior, s.external.task? pid1 = some prior ∧ prior.phase = .blocked entry wait

/-- Trace the checked scalar iterator from the first reply through every
retry. A decision that does not handle PID 1's read needs only to preserve
the entry and wait in its task, even when another task is selected. -/
theorem read_wait_iterator_of_peer_frame
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (retained : ReadWaitDescriptorRetained)
    (peers : ReadWaitPeerFrame) :
    ReadWaitIterator := by
  let checked (h : List Edge) (s : KernelState) := ∀ {t entry wait}, siteAt h s = .readFrame →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    CheckedReadWait (Syscalls.Files.Read.Arguments.decode (Engine.syscallArguments entry.context)) wait
  have trace {h s w} (inv : Invariant installed h s w) : checked h s := by
    induction inv.reached generalizing w with
    | boot ok loaded =>
      intro t entry wait _ found phase
      obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
      cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at user
      contradiction
    | @snoc h s d u es reach step ih =>
      let e := Edge.mk s d u es
      obtain ⟨cursor,arch⟩ := inv.prefix h.length e (by simp [e])
      have source : Invariant installed h s cursor := by simpa [e] using arch
      have mi := machine source
      intro t entry wait site found phase zero
      have clear : enterSite u = none := by simp [enterSite,found,phase,Task.Phase.isUser]
      have before : siteAt h s = .readFrame := by
        simpa [siteAt,clear,List.foldl_append] using site
      by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
      · obtain ⟨c,call,pid,nr⟩ := observed
        cases d with
        | reply a => exact read_reply_block_iterator source before step call pid nr found phase
        | resume tid a =>
          obtain ⟨who,prior,en,old,lookup,blocked,num,_,_⟩ := Contracts.Attempt.call_resume rfl call
          cases who.symm.trans pid
          have read : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
          have first := ih source before lookup blocked read
          obtain ⟨rfl,rfl⟩ := read_reblock_iterator source mi before step call pid nr lookup blocked
            read first retained found phase
          exact first
        | _ => cases call
      · obtain ⟨_,lookup,old⟩ := peers source mi before step found phase zero
          (fun c got who nr => observed ⟨c,got,who,nr⟩)
        exact ih source before lookup old zero
  intro h s w t entry wait inv _ site found phase zero
  have known := trace inv site found phase zero
  exact ⟨known.scalar,known.range⟩

/-- Classify every observed PID 1 read at the read site using its archived
first reply, its actual retries, and the kernel and descriptor frames. -/
theorem readCallClassified_of_peer_frame
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (retained : ReadWaitDescriptorRetained) (peers : ReadWaitPeerFrame) : ReadCallClassified :=
  readCallClassified_of_wait_origin (readWaitOrigin_of
    (read_wait_iterator_of_peer_frame machine retained peers) retained)

end ProvableZdr.Gate.Contracts.Wire
