import ProvableZdr.Gate.Proof.Sub.ReadParts.Machine
import ProvableZdr.Gate.Proof.ReadOutcome
import ProvableZdr.Gate.Proof.Sub.ReadParts.BlockedSession
import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameAt

/-! # Kernel frame and blocked session of PID 1's read at the read site

`readReplyFrame_of` proves `ReadReplyFrame` and `readBlockedSession_of` proves
`ReadBlockedSession` (stated in `BlockedSession.lean`). Both read the step through `KRel` (`MachineBssRel`): PID 1's read changes
only BSS-backing pages, PID 1's task, the session socket's queue and `current`. Both take
`RspAtHeaderRead` (the header buffer lies in BSS) until it lands. -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts.Wire Receive

/-- Every BSS byte is backed by a writable private page of space `⟨0⟩` (a copy of the private
`Receive.bssBackingWritable`). -/
private theorem bssBackingWritable {h s w addr} (inv : Invariant installed h s w)
    (range : Pid1BssAddress addr) :
    ∃ parent pm pb, s.external.space? ⟨0⟩ = some parent ∧
      parent.mappingAt? addr = some pm ∧ pm.backing = some pb ∧
      pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧ pb < s.external.backing.nextPage := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have machine := inv.endpoint.refined.machine
  obtain ⟨parent, pm, pb, space, mapped, back, perms, bound, _⟩ :=
    machine.images.segment member range.2
  rw [show bss.vaddr + (addr - 0x408000) = addr from Nat.add_sub_of_le range.1] at mapped
  have writable : pm.permissions.write = true := by rw [perms]; decide
  have anon : pm.kind = .privateAnonymous :=
    machine.privateWrites.anonymous parent space addr pm mapped writable
  exact ⟨parent, pm, pb, space, mapped, back, anon, writable, bound⟩

/-- File-backed pages back no BSS byte, so `KRel` keeps the filesystem. -/
private theorem files_of_krel {h s w u} {buf count : Nat} (inv : Invariant installed h s w)
    (rel : KRel buf count s.external u.external) : Ladder.FileSystemUnchanged s u := by
  refine ⟨rel.bss.fileSystem, fun page hp off hoff => rel.extra.bssPages page ?_ off hoff⟩
  intro sp hsp a ha hbp
  obtain ⟨parent, pm, pb, hpar, hmap, hback, _, hwr, _⟩ := bssBackingWritable inv ha
  obtain rfl := Option.some.inj (hsp.symm.trans hpar)
  have hpb : pb = page := by
    simp only [VM.backingPage, hmap, hback, Option.bind_some] at hbp
    exact Option.some.inj hbp
  subst hpb
  exact inv.endpoint.refined.machine.privateWrites.disjoint sp hsp a pm pb hmap hwr hback hp

private theorem readByte?_none_backing {sp : AddressSpace} {b b' : BackingStore} {acc : AddressSpace.Access} {a : Nat}
    (h : sp.readByte? b acc a = none) : sp.readByte? b' acc a = none := by
  unfold AddressSpace.readByte? at h ⊢
  cases hr : sp.resolve a with
  | none => simp
  | some tup =>
    rcases tup with ⟨m, p, o⟩
    by_cases ok : m.permissions.allows acc = true
    · simp [hr, ok] at h
    · simp [hr, ok]

/-- An unreadable PID-1 byte stays unreadable across `KRel`. -/
private theorem gateByte_none_of_krel {s u : KernelState} {buf count : Nat} {t : Task}
    (rel : KRel buf count s.external u.external) (found : s.external.task? pid1 = some t)
    {a : Nat} (old : Control.gateByte s a = none) : Control.gateByte u a = none := by
  obtain ⟨t', found', hsp, -⟩ := rel.bss.pid1Meta t found
  change gateByteData s.external a = none at old
  change gateByteData u.external a = none
  unfold gateByteData at old ⊢
  have hspace : u.external.space? t'.space = s.external.space? t.space := by
    simp only [KernelData.space?, rel.bss.spaces, hsp]
  simp only [found, found', hspace, bind, Option.bind] at old ⊢
  cases hs : s.external.space? t.space with
  | none => rfl
  | some sp =>
    simp only [hs] at old ⊢
    by_cases user : AddressSpace.isUserAddress a = true
    · simp only [user, ↓reduceIte] at old ⊢
      exact readByte?_none_backing old
    · simp only [user] at old ⊢
      simp

/-- The saved scalar receive of a blocked PID-1 read, from the machine history. -/
private theorem waitOrigin : ReadWaitOrigin :=
  readWaitOrigin_of (read_wait_iterator_of_peer_frame @reached_machineInv readWaitDescriptorRetained_of_fds
    read_wait_peer_frame) readWaitDescriptorRetained_of_fds

/-- The read-site step's kernel relation and events, and the entry and file of a wait it leaves
PID 1 blocked on. -/
theorem readSite_krel (rsp : RspAtHeaderRead) {h s w d u es c}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    KRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external ∧ es = [] ∧
    ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c → u.external.task? pid1 = some task →
      task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd := by
  obtain ⟨pos, bss, _⟩ := readSite_buffer_bss rsp inv site call pid nr
  apply readSite_krel_at inv mi site step call pid nr pos bss
  intro task entry wait found phase zero
  obtain ⟨file, flags, shape, _, _⟩ := waitOrigin inv mi site found phase zero
  exact ⟨file, flags, shape⟩

/-- `ReadBlockedSession`, given the RSP fact at the header read. -/
theorem readBlockedSession_of (rsp : RspAtHeaderRead) : ReadBlockedSession := by
  intro h s w d u es c inv mi site step call pid nr ch task entry wait hch found phase
  obtain ⟨rel, _, blocked⟩ := readSite_krel rsp inv mi site step call pid nr
  exact blocked_session_of_krel rel (fun wait => blocked ch task entry wait hch found) hch phase

/-- `ReadReplyFrame`, given the RSP fact at the header read. -/
theorem readReplyFrame_of (rsp : RspAtHeaderRead) : ReadReplyFrame := by
  intro h s w d u es c inv mi site step call pid nr
  obtain ⟨rel, esNil, _⟩ := readSite_krel rsp inv mi site step call pid nr
  have miU := machineInv_step inv mi step
  obtain ⟨t, found, _⟩ := inv.endpoint.pid1Process.task
  refine ⟨?_, rel.bss.nsmRequests, files_of_krel inv rel, ?_, miU.engineSockets, miU.pid1.pid1Quiet,
    miU.pid1.pid1Process, miU.pid1.noKvm, rel.extra.taskKeys, fun g hg => rel.bss.processes ▸ hg,
    fun a lo hi => gateByte_none_of_krel rel found (inv.endpoint.memory.lowPagesClear a lo hi)⟩
  · show es.filterMap installed.vsock.output = []
    rw [esNil]; rfl
  · intro tid
    show u.external.ttys.get? tid = s.external.ttys.get? tid
    rw [rel.extra.ttys]

end ProvableZdr.Gate.Proof.ReadParts
