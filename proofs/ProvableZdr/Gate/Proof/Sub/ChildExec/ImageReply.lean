import ProvableZdr.Gate.Proof.Sub.ChildExec.ImageSetter

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

theorem reply_handler {s u tid answers es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ result, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result ∧
      Engine.completeSyscall P s tid result = .next u es := by
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | ok result => rw [run] at step; exact ⟨result,rfl,step⟩
  | error stop => rw [run] at step; cases stop <;> contradiction

/-- A positive fallthrough of a measured setter implies that the handler and
the actual syscall edge returned zero. Its caller supplies the next history row. -/
theorem setter_reply {s u tid p j xs answers es result val} (svc : ChildService) (post : svc.region = .post)
    (mi : MachineInv s) (frame : SetupFrame s tid p) (ker : KernelPath s u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (num : (Engine.syscallNumber call.entry.context).toNat = svc.wrapper.nr)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (out : result.outcome = .returns val) (done_ : Engine.completeSyscall P s tid result = .next u es) (sign : SetterResult val)
    (mark : ∀ k, service k = svc → Word s tid k → Good tid xs k.val →
      (Edge.mk s (.reply answers) u es).call = some ⟨tid,svc.wrapper.nr,Engine.syscallArguments call.entry.context,some 0⟩ →
      Good tid (xs ++ [⟨s,.reply answers,u,es⟩]) (k.val + 1)) :
    Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have ip := (pending_post svc post held frame.saved.dupNumber call num).2.1
  obtain ⟨k,which,word,good⟩ := pending_history svc post call ip old
  intro r shown
  obtain ⟨resumed,ax,seen⟩ := surviving_return mi call pending ran out done_ shown
  apply returned_history svc post which word ker shown ((kernel_pc ker shown call clean).trans ip) resumed
  intro _ ok
  rw [ax] at ok
  rcases sign with rfl | neg
  · apply mark k which word good
    simpa only [num,show (0 : BitVec 64).toInt = 0 by decide] using seen
  · rw [neg] at ok; contradiction

theorem credential_position {s u tid p j xs answers es result} (kind : Setresid.Kind)
    (mi : MachineInv s) (frame : SetupFrame s tid p) (ker : KernelPath s u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = setresNumber kind)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  obtain ⟨val,out,sign⟩ := credential_sign kind (number ▸ ran)
  apply setter_reply (credentialService kind) (by cases kind <;> rfl) mi frame ker held clean old call pending
    (by rw [number]; cases kind <;> rfl) ran out done_ sign
  intro k svc _ good seen
  cases kind with
  | group =>
    have which := (by decide +kernel : ∀ i : Index, service i = .gid → i = 0) _ svc
    subst k
    exact Seen.mark good (show Measured tid _ .gid from ⟨answers,_,rfl,seen⟩)
  | user =>
    have which := (by decide +kernel : ∀ i : Index, service i = .uid → i = 1) _ svc
    subst k
    exact Seen.mark good (show Measured tid _ .uid from ⟨answers,_,rfl,seen⟩)

theorem limit_position {s u tid p j xs answers es result} (mi : MachineInv s)
    (frame : SetupFrame s tid p) (ker : KernelPath s u tid) (held : Holds rules tid p (.setup j) s)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (rows : LimitWords.Rows s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have num : (Engine.syscallNumber call.entry.context).toNat = ChildService.limit.wrapper.nr := by rw [number]; rfl
  have ip := (pending_post .limit rfl held frame.saved.dupNumber call num).2.1
  let view := entryView call.entry
  have saved : taskResume? s tid = some view :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  let args := Prlimit64.Arguments.decode (Engine.syscallArguments call.entry.context)
  have pair : args.newLimit = 0x447bb0 := (frame.path.limits view saved).pair (.inr ⟨rfl,ip⟩)
  have zero : args.oldLimit = 0 := (frame.path.limits view saved).output (.inr ⟨rfl,ip⟩)
  obtain ⟨val,out,sign⟩ := limit_sign zero (fun _ => by change VM.AccessOk _ .read args.newLimit.toNat 16; rw [pair]; exact limit_pair_readable frame.path.storage.memory call) (number ▸ ran)
  apply setter_reply .limit rfl mi frame ker held clean old call pending num ran out done_ sign
  exact fun _ _ word good seen => mark_limit frame held rows word call ip seen good

end ProvableZdr.Gate.Proof.Sub.ChildExec.ImageHistory
