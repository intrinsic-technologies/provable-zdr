import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecDescriptions
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop.ModeledDescriptions
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files
open KernelFrame Walk Installs

private theorem device {k u nr raw} (old : ModeledDescriptions k) (net : OnlyVsockSockets k)
    (ordinary : nr ≠ 41 ∧ nr ≠ 293) (frame : Device nr raw k u) : ModeledDescriptions u := by
  obtain ⟨v,m,growth,body,tail⟩ := frame
  have head := old.kept growth.quiet.files
  have sockets := growth.induct_state net (by
    intro k id start count region _ h
    unfold StackGrowth.grow
    split <;> exact h)
  apply ModeledDescriptions.kept _ tail.files
  cases body with
  | dup change =>
    rcases change with rfl | ⟨table,caller,d,_,_,_,placed | ⟨fd,es,released⟩⟩
    · exact head
    · rw [placed]; exact head
    · exact ModeledDescriptions.kept (k := v.modifyFileTable caller.fileTable _) head
        (Quiet.releaseChecked (by exact fun id sock h => sockets id sock h) released).files
  | arch change =>
    rcases change with handled | ⟨tid,task,entry,_,_,rfl⟩
    · exact head.kept handled.replied.files
    · exact head
  | socket _ => exact (ordinary.1 rfl).elim
  | pipe _ => exact (ordinary.2 rfl).elim

private theorem bootLoad {p exe argv envp cfg boot choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg boot choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh boot) :
    ModeledDescriptions s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  intro id f found
  contradiction

private theorem network {p s u id event es} (old : ModeledDescriptions s.external)
    (step : Engine.step p s (.network id event) = .next u es) : ModeledDescriptions u.external := by
  intro fd f found target
  have same := congrArg (fun v : EngineProjection.EngineSocketView => v.file fd)
    (EngineProjection.network_view step)
  let frame (x : OpenFile) := match x.target.testEpoll with
    | .is _ => {x with target := .epoll {}}
    | .isNot | .unknown => x
  change (u.external.openFiles.openFiles.get? fd).map frame =
    (s.external.openFiles.openFiles.get? fd).map frame at same
  cases prior : s.external.openFiles.openFiles.get? fd with
  | none => simp only [found,prior,Option.map_some,Option.map_none] at same; contradiction
  | some g =>
    have eq : frame f = frame g := Option.some.inj (by simpa only [found,prior,Option.map_some] using same)
    have left : (frame f).target = .external := by simp only [frame,target]; exact target
    have right := (congrArg OpenFile.target eq).symm.trans left
    unfold frame at right
    split at right <;> first | contradiction | exact old fd g prior right

private theorem reply {s u answers es} (mi : MachineInv s) (old : ModeledDescriptions s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : ModeledDescriptions u.external := by
  cases KernelFrame.reply mi step with
  | syscall call r pending ran done_ allowed _ _ _ _ common fork _ _ devices _ _ _ _ exec ex after =>
    apply ModeledDescriptions.kept _ after.child.files
    rcases child_reply_census_split _ allowed with usual | field | special
    · exact old.kept (common usual).replied.files
    · by_cases socket : Engine.syscallNumber call.entry.context = 41
      · exact socketCall old (socket ▸ ran)
      by_cases pipe : Engine.syscallNumber call.entry.context = 293
      · exact pipeCall old (pipe ▸ ran)
      exact device old mi.sockets ⟨socket,pipe⟩ (devices field)
    · simp only [openReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with n | n | n | n
      · exact openCall old ((BitVec.eq_of_toNat_eq n : Engine.syscallNumber call.entry.context = 2) ▸ ran)
      · have files := (fork (BitVec.eq_of_toNat_eq n)).tables.2.2.1
        exact fun id f row => old id f (files ▸ row)
      · exact old.kept (exec (BitVec.eq_of_toNat_eq n))
      · exact old.kept (ex (BitVec.eq_of_toNat_eq n)).files
  | exit r current found phase ran done_ stage _ _ _ _ _ after =>
    exact (old.kept stage.files).kept after.child.files
  | start =>
    have rows : ScheduleRows.Kept s.external u.external := by assumption
    exact fun id f row => old id f (rows.opened ▸ row)

private theorem step {s u d es} (mi : MachineInv s) (old : ModeledDescriptions s.external)
    (edge : Engine.step P s d = .next u es) : ModeledDescriptions u.external := by
  cases d with
  | run _ =>
    rcases (KernelFrame.run mi edge).tasks with kept | ⟨tid,mid,task,entry,_,kept,_,eq⟩
    · exact old.kept kept.files
    · rw [eq]; exact old.kept kept.files
  | schedule _ => exact old.kept (KernelFrame.schedule mi edge).tasks.files
  | resume _ _ => exact old.kept (KernelFrame.resume mi edge).files
  | reply _ => exact reply mi old edge
  | network _ _ => exact network old edge
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi edge).elim

private theorem history {h s} (reach : Reached installed h s)
    (archive : ∀ e ∈ h, MachineInv e.before) : ModeledDescriptions s.external := by
  induction reach with
  | boot _ loaded =>
    unfold sBoot at loaded
    rw [Qemu.read_image] at loaded
    exact bootLoad loaded ⟨rfl, rfl, rfl⟩
  | @snoc pre s d u es earlier edge ih =>
    let e : Edge := ⟨s,d,u,es⟩
    exact step (archive e (by simp [e])) (ih (fun e mem => archive e (List.mem_append_left _ mem))) edge

/-- Every description seen by the execve writer scan has a modeled target,
even if it has no descriptor in the current task's table. -/
theorem of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ModeledDescriptions s.external := history inv.reached src.prefixMachine

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop.ModeledDescriptions
