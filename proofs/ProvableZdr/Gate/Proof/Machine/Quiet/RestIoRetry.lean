import ProvableZdr.Gate.Proof.Machine.Quiet.RestIoReply
import ProvableZdr.Gate.Proof.Machine.Quiet.RestRetryLayout
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.PhaseWindows Extra.KernelStop

private def ioWait : Wait → Prop
  | .pipeRead .. | .pipeWrite .. | .pipeReadv .. | .pipeWritev ..
  | .socket (.vsock (.receive _)) | .socket (.vsock (.send _)) => True
  | _ => False

private theorem saved_io {en reason} (saved : ParentWaitArgs en reason)
    (nr : (Engine.syscallNumber en.context).toNat ∈ [0,1]) : ioWait reason := by
  cases reason <;> simp_all [ioWait,ParentWaitArgs]
  all_goals repeat' first | split at saved | contradiction | simp_all

private theorem chosen_io {base t en reason op} (io : ioWait reason)
    (choice : Resume.ChosenBody pid1 t en reason op) : ExactWalk.Keeps (IoStorage base) op := by
  have gate : GateWait reason := by
    cases reason <;> simp_all only [ioWait, GateWait]
    -- `SocketWait` has only `vsock`, so the socket case may already be closed
    all_goals (rename_i sock; cases sock <;> simp_all only [GateWait, ioWait])
  have noChild : ∀ target a u, reason ≠ .child target a u := by
    intro target a u eq
    subst reason
    exact io
  intro c last out old ran
  exact (privconst% ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactWalk.chosenOther)
    (F := IoStorage base) gate noChild choice old ran

private theorem release_storage {base k u files es} (image : ImageStorage base k) (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseOpenFilesChecked files = .ok (u,es)) : ImageStorage base u := by
  -- The checked release (LinuxLemmas/Close) folds `releaseOpenFileChecked` over the files
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact (KernelData.releaseFold_rec (fun g => ImageStorage base g ∧ VM.NoKvm g ∧ OnlyVsockSockets g)
    ⟨image, free, sockets⟩
    (fun g file _ h _ e => by
      subst e
      have kept := release_file_pure g file h.2.1 h.2.2
      exact ⟨h.1.trans (.same kept.spaces kept.backing), kept.free, kept.sockets⟩) fold).1

private theorem io_trace {k u t en reason} (pk : PrefixData k) (iso : ParentIsolation k)
    (ready : Files.DeliveryReady k) (found : k.task? pid1 = some t) (io : ioWait reason)
    (trace : Resume.RetryTrace k u pid1 t en reason) : ImageStorage k u := by
  obtain @⟨op,c,mid,out,committed,es,chosen,initial,ran,record,release⟩ := trace
  let selected := {k with current := some pid1}
  have sel : IoStorage k selected := (IoStorage.start pk iso).advance
    (.of_frame (.of_tables rfl rfl (fun _ t hit => ⟨t,hit,rfl⟩) (Nat.le_refl _))) rfl (.same rfl rfl)
  have start : IoStorage k (Resume.started k pid1 t en) := sel.advance
    (.setTask selected pid1 {t with phase := .syscall en} found rfl) rfl (.same rfl rfl)
  have pk' := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixResume ProvableZdr.Gate.Proof.PrefixResume.started_avoid)
    (entry := en) (fun _ => True) found
  have ok : ExactWalk.State (IoStorage k) c.kernel := by
    rw [initial]
    exact ⟨start,pk'.2.2.ready ready,(pk'.1.prefixData pk).noKvm,(pk'.1.prefixData pk).sockets⟩
  have kept := chosen_io io chosen ok ran
  let final := {committed with current := Resume.restoredSelection k committed out}
  have last : ImageStorage k final ∧ VM.NoKvm final ∧ OnlyVsockSockets final := by
    cases record <;> exact ⟨kept.1.image.trans (.same rfl rfl),⟨kept.2.2.1.files,kept.2.2.1.vms⟩,kept.2.2.2⟩
  exact release_storage last.1 last.2.1 last.2.2 release

/-- Every scalar read or write has the loaded image at its endpoint, including
pipe and VSOCK retries and their held-file release. -/
theorem io_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr ∈ [0,1]) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    exact io_reply_layout inv src target step seen pid nr
  · change d = .resume c.tid a at dec
    rw [pid] at dec
    subst d
    obtain ⟨_,t,en,reason,found,phase,num,_⟩ := Contracts.Attempt.call_resume rfl seen
    have io := saved_io (src.extra.stop.pid1WaitArgs found phase) (num ▸ nr)
    exact retry_layout_of_trace inv src target step found phase fun data safe ready row taken =>
      io_trace data safe ready row io taken

end ProvableZdr.Gate.Proof.QuietRest
