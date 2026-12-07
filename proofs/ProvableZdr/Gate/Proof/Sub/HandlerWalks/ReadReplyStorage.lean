import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Contracts Receive
open Pid1OpenSites.Launch

private theorem continue_run {α β} {c : Context} {m : SysM α} {f : α → SysM β} {post}
    (safe : ∀ id st n rem, m.run c ≠ .error (.input (.grewStack id st n rem)))
    (next : ∀ v mid, m.run c = .ok (v,mid) → CopyRun mid (f v) post) : CopyRun c (m >>= f) post :=
  CopyRun.bind (CopyRun.of_result safe next)

/-- Descriptor checks either return an error before touching memory or select the
pipe's measured scalar iterator. -/
theorem read_native_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en) (args : Read.Arguments)
    (pipe : Nsm.PipeFd args.descriptor.toNat c.kernel) (span : ReadSpan args.buffer.toNat args.count.toNat) :
    CopyRun c (Read.execute args) (fun _ last => ReadStorage c.kernel last.kernel) := by
  unfold Read.execute
  apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run c = .ok (c,c) from rfl)
  dsimp only
  apply continue_run
  · intro _ _ _ _ bad
    unfold getFileTable at bad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad
    split at bad <;> cases bad
  intro table c1 tableRun
  obtain ⟨rfl,tableAt⟩ := Transfers.run_getFileTable tableRun
  apply continue_run
  · intro _ _ _ _ bad
    unfold getAddressSpace at bad
    simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad
    split at bad <;> cases bad
  intro space c2 spaceRun
  apply continue_run
  · intro _ _ _ _ bad
    unfold descriptorContext? at bad
    repeat' first | cases bad | split at bad
  intro d c3 fdRun
  have same := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases d with
  | none =>
    exact ⟨.same (congrArg KernelData.spaces same) (congrArg KernelData.backing same) (congrArg KernelData.fileSystem same),same ▸ id⟩
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile tableAt (fd ▸ d.descriptorPresent) d.openFilePresent
    apply continue_run
    · exact fun _ _ _ _ => (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers ProvableZdr.Gate.Proof.PrefixTransfers.checkRead_no_grew) _ _ _ _
    intro check m checked
    have hm := (Transfers.checkedRead _ _ _ _ checked).trans same
    cases check with
    | error err =>
      exact ⟨.same (congrArg KernelData.spaces hm) (congrArg KernelData.backing hm) (congrArg KernelData.fileSystem hm),hm ▸ id⟩
    | ok valid =>
      change CopyRun m (FileOperations.read d space args.buffer args.count valid) _
      unfold FileOperations.read
      split <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | (simpa only [hm] using (issued_pipe_storage (c := m) (hm ▸ ready) (hm ▸ found) pending d.entry.openFileId d.openFile _ _ _ span))
        | contradiction

/-- A scalar pipe read, including EOF, short reads, and EFAULT, can change only
backing bytes inside the outgoing launch buffer. -/
theorem read_reply_layout {h s w u es a c i q} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (cs : CallStep h ⟨s,.reply a,u,es⟩ c i q)
    (nr : c.nr = 0) (site : ReadSiteFacts ⟨s,.reply a,u,es⟩ c q)
    (span : ReadSpan c.args.arg2.toNat c.args.arg3.toNat) :
    Control.ImageLayout (h ++ [⟨s,.reply a,u,es⟩]) u ∧ Control.PrivateBacking u ∧ Control.PrivateWrites u.external := by
  obtain ⟨r,dispatch,finish⟩ := Proof.Files.pid1_dispatch inv.endpoint.pid1Process step cs.call cs.tid
  obtain ⟨ref,_,_,_,_⟩ := Attempt.call_reply rfl cs.call
  obtain ⟨f,id,atFile,target⟩ := site.file
  have pipe := pipeFd_of_reply_file ref atFile target
  obtain ⟨row,phase,selected⟩ := Attempt.ref_task ref
  have sel := selected.trans (congrArg some cs.tid)
  have found : s.external.task? pid1 = some ref.task := cs.tid ▸ row
  rw [nr] at dispatch
  have delivery := Proof.Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨handled,normal⟩ := Handlers.read delivery mi.sockets (KernelFrame.callerTargets mi (cs.tid ▸ ref)) dispatch
  apply copy_layout_of_reply inv mi finish handled normal
  let start : Context := ⟨s.external,a,[],none,Engine.cpuInfo P⟩
  have checked := read_native_storage (c := {start with failedGrowths := some []})
    (BssSpaceReady.of_inv inv sel) found phase (Read.Arguments.decode c.args) pipe span
  obtain ⟨last,ran,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Read.execute (Read.Arguments.decode a))) rfl dispatch
  obtain ⟨mid,actual,same⟩ := first_run_of_no_growth (c := start) (fun _ _ _ _ => checked.no_growth) ran
  have memory := checked.ok actual
  rw [release (same ▸ memory.clean inv.endpoint.noKvm),same]
  exact memory.memory

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
