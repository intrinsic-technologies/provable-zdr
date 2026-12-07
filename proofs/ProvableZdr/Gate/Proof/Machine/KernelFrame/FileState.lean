import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.ScheduleRows

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem domain_back {k u child} (rows : ScheduleRows.Kept k u) (domain : ProcessDomain u child) :
    ProcessDomain k child := by
  apply domain.of_domains
  · intro t mem
    have same := congrArg Option.isSome (rows.tasks t)
    simp only [Option.isSome_map] at same
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (same.trans (Std.TreeMap.mem_iff_isSome_getElem?.mp mem))
  · intro p mem
    have same := congrArg Option.isSome (rows.groups p)
    simp only [Option.isSome_map] at same
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (same.trans (Std.TreeMap.mem_iff_isSome_getElem?.mp mem))

theorem Stored.file7 {k u} (store : Stored k u) (rows : ScheduleRows.Kept k u) (old : Files.File7 k) :
    Files.File7 u := by
  have fs : u.fileSystem = k.fileSystem := by
    have eq := congrArg KernelData.fileSystem store.fields
    exact eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [fs] using old.metadata
  · simpa only [fs] using old.metadataContents
  · simpa only [fs, rows.opened] using old.ofd
  · obtain ⟨lim, found⟩ := old.limits
    exact ⟨lim, store.writer.trans found⟩
  · intro size pages found
    rw [fs] at found
    have prev := old.vm size pages found
    refine ⟨store.backing ▸ prev.layout, store.backing ▸ prev.canonical, ?_, ?_⟩
    · simpa only [KernelData.space?, store.spaces] using prev.pid1Unmapped
    · intro domain
      simpa only [VM.NoFileMappings, store.spaces] using prev.noMappings (domain_back rows domain)

/-- An unchanged backing store and set of address spaces preserve every PID-1 user byte
when the task frame retains PID 1's address-space selector. -/
theorem Stored.gateByte {s u : KernelState} (store : Stored s.external u.external)
    (rows : ScheduleRows.Kept s.external u.external) (child : ChildKept s.external u.external) (addr : Nat) :
    Control.gateByte u addr = Control.gateByte s addr := by
  cases now : u.external.task? pid1 with
  | none =>
    have absent := rows.tasks pid1
    rw [now] at absent
    cases old : s.external.task? pid1 with
    | none => simp only [Control.gateByte, now, old, Option.bind_eq_bind, Option.bind_none]
    | some t => rw [old] at absent; contradiction
  | some t =>
    obtain ⟨prior, was, fields⟩ := child.tasks pid1 t now
    simp only [Control.gateByte, now, was, Option.bind_eq_bind, Option.bind_some, fields.1, KernelData.space?, store.spaces, store.backing]

end ProvableZdr.Gate.Proof.KernelFrame
