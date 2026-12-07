import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteCase
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsCore

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.KernelStop.IoFrames

/-- Access modes belong to open descriptions and survive fork and descriptor duplication. -/
def ReadOnly (k : KernelData) : Prop :=
  ∀ id f, k.openFiles.openFiles.get? id = some f → f.target = .file 6 → ¬ f.Writable

theorem readOnly_boot {b s} (loaded : sBoot installed gateElf b = some s) : ReadOnly s.external := by
  intro id f hit
  rw [boot_no_files loaded id] at hit
  cases hit

theorem ReadOnly.of_rows {k u : KernelData} (old : ReadOnly k)
    (rows : ∀ i f, u.openFiles.openFiles.get? i = some f → ∃ g, k.openFiles.openFiles.get? i = some g ∧
      f.status = g.status ∧ TargetKept g.target f.target) :
    ReadOnly u := by
  intro id f hit file writable
  obtain ⟨g, found, status, same⟩ := rows id f hit
  have target : g.target = .file 6 := by
    rcases same with eq | ⟨_, _, eq, _⟩ | ⟨_, _, eq, _⟩ | ⟨_, _, eq, _⟩
    · exact eq.symm.trans file
    all_goals rw [file] at eq; cases eq
  apply old id g found target
  simpa only [OpenFile.Writable, OpenFile.hasFlag, status] using writable

theorem ReadOnly.of_kept {k u : KernelData} (old : ReadOnly k) (rows : FilesKept k u) :
    ReadOnly u := old.of_rows rows.opened

theorem ReadOnly.of_files {k u : KernelData} (old : ReadOnly k) (rows : u.openFiles = k.openFiles) :
    ReadOnly u := by
  intro id f hit
  exact old id f (rows ▸ hit)

theorem ReadOnly.install {k : KernelData} (old : ReadOnly k) (table fd) (f : OpenFile) (flag)
    (added : f.target = .file 6 → ¬ f.Writable) : ReadOnly (k.installOpenFile table fd f flag) := by
  intro id g row
  rw [openFiles_installOpenFile] at row
  split at row
  · cases row
    exact added
  · exact old _ _ row

theorem ReadOnly.excluded {s : KernelState} {tid} (old : ReadOnly s.external)
    (call : KernelData.PendingSyscall s.external tid) : MarkerWriteExcluded s call := by
  intro _ f row
  simp only [Quiet.rawFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at row
  obtain ⟨_, _, fd, _, hit⟩ := row
  exact old fd.openFileId f hit

/-- Restrict the archive to the source of each edge. The caller need only classify syscall replies. -/
theorem readOnly_history {h s w} (inv : Invariant installed h s w)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (reply : ∀ {pre x v answers u es}, Invariant installed pre x v → MachineInv x →
      (∀ e ∈ pre, MachineInv e.before) → ReadOnly x.external →
      Engine.step P x (.reply answers) = .next u es → ReadOnly u.external) : ReadOnly s.external := by
  induction inv.reached generalizing w with
  | boot _ loaded => exact readOnly_boot loaded
  | @snoc pre before d after_ es _ step ih =>
    let e : Edge := ⟨before,d,after_,es⟩
    obtain ⟨v, arch⟩ := inv.prefix pre.length e (by simp [e])
    have prior : Invariant installed pre before v := by simpa [e] using arch
    have earlier : ∀ a ∈ pre, MachineInv a.before := fun a mem => machines a (List.mem_append_left _ mem)
    have mi := machines e (by simp [e])
    have old := ih prior earlier
    cases d with
    | reply answers => exact reply prior mi earlier old step
    | run i => exact old.of_files (ForkHistory.Pid1FdsEq.TablesOpenEq.run mi step).files
    | schedule pick => exact old.of_files (ForkHistory.Pid1FdsEq.TablesOpenEq.schedule
        (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step).files
    | resume tid answers => exact old.of_kept (KernelFrame.resume mi step).files
    | network id ev =>
      obtain ⟨_,_,_,_,_,rows⟩ := network_child_tables step
      apply old.of_rows
      intro i f hit
      obtain ⟨g,was,st,changed | eq⟩ := rows i f hit
      · exact ⟨g,was,st,.inr (.inl changed)⟩
      · exact ⟨g,was,st,.inl eq⟩
    | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Marker
