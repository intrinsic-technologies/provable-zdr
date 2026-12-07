import ProvableZdr.Gate.Proof.Sub.SealSite.ServingSites
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.ChildArmWired
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PostFork
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.PrepareWalk
import ProvableZdr.Gate.Contracts.Reply.WrapperIssue
import ProvableZdr.Gate.Contracts.Reply.PacketSource
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Serving

/-! A positive session packet must come from a PID-1 write. The only launch
write uses the prepare routine's input pipe. A stream packet requires a socket.
Socket closes can change the active sockets while preserving the session bytes. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Sub.Kept
open Sub.Pid1OpenSites.Launch

private theorem saved_pending {h s task entry nr} (saved : SavedCall h s task entry nr)
    (p : KernelData.PendingSyscall s.external pid1) : task = p.task ∧ entry = p.entry := by
  have eq : task = p.task := Option.some.inj (saved.found.symm.trans (Option.get_mem p.present))
  subst task
  have phase := Cleanup.phase_of_pending p
  rcases saved.saved with seen | ⟨_, seen⟩ <;> rw [phase] at seen <;> cases seen
  exact ⟨rfl, rfl⟩

/-- A launch write uses the descriptor for the input pipe, including its saved entry. -/
private theorem launch_write_pipe (starting : LaunchStarting) {h w c} {e : Edge} {file}
    (source : Invariant installed h e.before w) (site : siteAt h e.before = .launch)
    (seen : e.call = some c) (pid : c.tid = pid1) (one : c.nr = 1)
    (found : e.callFile c = some file) : ∃ id, file.target = .pipe id := by
  obtain ⟨task, entry, saved, _, desc⟩ := Sub.HandlerWalks.saved_of_call site seen pid
  by_cases prep : Prepare h e.before
  · obtain ⟨_, walk⟩ := good_all (fun inv => inv.sourceFacts.machine)
      (fun inv => Pid1Prov.prepInv_of_source inv inv.sourceFacts) starting source prep
    have outside (solo : CryptoBridge.Solo pid1 e.before) : False := by
      obtain ⟨t, atT, user⟩ := solo.user
      cases Option.some.inj (atT.symm.trans saved.found)
      rcases saved.saved with ph | ⟨_, ph⟩ <;> rw [ph] at user <;> cases user
    have number (p : KernelData.PendingSyscall e.before.external pid1) :
        (Engine.syscallNumber p.entry.context).toNat = 1 :=
      (saved_pending saved p).2 ▸ saved.number.trans one
    cases walk with
    | pre solo | panic solo => exact (outside solo).elim
    | body _ state => exact (outside state.solo).elim
    | prep st =>
      rcases PrepStage.solo_or_pending st with solo | ⟨_, pending⟩ |
        ⟨id, fd, count, _, pending⟩ | ⟨_, _, _, pending⟩
      · exact (outside solo).elim
      · obtain ⟨p, _, nr, _⟩ := pending.call
        exact absurd (nr ▸ number p) (by decide)
      · obtain ⟨p, _, _, arg, _⟩ := pending.call
        obtain ⟨rfl, rfl⟩ := saved_pending saved p
        have index : ((Engine.syscallArguments p.entry.context).arg1.setWidth 32).toNat = fd := by
          have bound := pending.pipe0.fd0Lt
          rw [arg, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        obtain ⟨writer, lookup, target, _⟩ := pending.pipe0.wrExist
        rw [desc, savedFile, Cleanup.phase_of_pending p, index, lookup] at found
        exact ⟨id, Option.some.inj found ▸ target⟩
      · obtain ⟨p, _, nr, _⟩ := pending.call
        exact absurd (nr ▸ number p) (by decide)
  · have numbers := Sub.ChildAssembly.postForkNumbers_wired source saved prep
    rw [one] at numbers
    exact absurd numbers (by decide)

private theorem serv_raw_edge (starting : LaunchStarting) {h w} {e : Edge}
    (source : Invariant installed h e.before w)
    (valid : (monAt installed (h ++ [e])).valid = true)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (span : ∀ ctx, Here e.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ servRow.live ++ servRow.anchors, onSpan h ctx p) :
    rawAt installed (h ++ [e]) = rawAt installed h := by
  have small (parent : e.actor = some pid1) (id : Nat) (bs : ByteArray)
      (stream : SocketOp.stream id bs ∈ e.events.filterMap installed.vsock.output) : bs = .empty := by
    apply Classical.byContradiction
    intro positive
    obtain ⟨c, file, seen, pid, fileAt⟩ := Contracts.Reply.stream_file valid parent stream
    obtain ⟨_, _, _, _, _, use, num, _⟩ := Contracts.Reply.packet_entry source
      (Contracts.Reply.parent_dispatch source seen pid step)
    have one := num.trans (GateContract.positiveStreamWrite source step seen pid stream positive use)
    obtain ⟨task, entry, found, carries, nr⟩ := Pid1Entries.carried_of_call seen pid
    have row := Pid1Entries.Phase.saved_row (parts_of_inv source).machine found carries
    obtain ⟨p, mem, on⟩ := span _ (.inr ⟨task, entry, found, carries, rfl⟩)
      (Pid1Entries.Serving.reached_of_row row)
    rcases serv_call_site source found carries mem on with site | ⟨_, clock⟩
    · obtain ⟨_, pipe⟩ := launch_write_pipe starting source site seen pid one fileAt
      have socket := Contracts.Reply.stream_target valid seen fileAt stream
      rw [pipe] at socket
      cases socket
    · exact absurd (one.symm.trans (nr.trans clock)) (by decide)
  have stable := (privconst% ProvableZdr.Gate.Contracts.Reply.PacketSource
    ProvableZdr.Gate.Contracts.Reply.quiet_ops) (vsockOut installed.vsock (history h))
      e.actor (e.events.filterMap installed.vsock.output) small
  simpa only [rawAt, vsockOut, history, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] using stable

private theorem raw_append {h : List Edge} (rest : List Edge)
    (keep : ∀ pre x tail, rest = pre ++ x :: tail →
      rawAt installed ((h ++ pre) ++ [x]) = rawAt installed (h ++ pre)) :
    rawAt installed (h ++ rest) = rawAt installed h := by
  induction rest generalizing h with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (h := h ++ [x]) (by
      intro pre y end_ cut
      simpa [List.append_assoc] using keep (x :: pre) y end_ (by simp [cut]))
    have head := keep [] x xs rfl
    simpa [List.append_assoc] using tail.trans (by simpa using head)

/-- Between the launch call and the seal, the raw session bytes stay fixed. -/
theorem serv_suffix_raw (starting : LaunchStarting) {h s w h0 e0 rest}
    (inv : Invariant installed h s w) (split : h = h0 ++ e0 :: rest)
    (stay : ∀ pre e tail, rest = pre ++ e :: tail → ∀ ctx, Here e.before ctx →
      ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ servRow.live ++ servRow.anchors, onSpan (h0 ++ e0 :: pre) ctx p) :
    rawAt installed h = rawAt installed (h0 ++ [e0]) := by
  rw [show h = (h0 ++ [e0]) ++ rest by simpa [List.append_assoc] using split]
  apply raw_append
  intro pre x tail cut
  have atX : h = (h0 ++ e0 :: pre) ++ x :: tail := by rw [split, cut]; simp
  obtain ⟨_, source⟩ := inv_split inv atX
  have member : x ∈ h := by rw [atX]; simp
  have valid := Proof.Launch.monAt_valid_prefix installed ((h0 ++ e0 :: pre) ++ [x]) tail
    (by simpa [atX, List.append_assoc] using inv.endpoint.monitor)
  simpa [List.append_assoc] using serv_raw_edge starting source valid
    (Cleanup.reached_member_step inv.reached member) (stay pre x tail cut)

end ProvableZdr.Gate.Proof.Sub.SealSite
