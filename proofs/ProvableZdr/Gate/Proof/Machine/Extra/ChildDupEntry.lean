import ProvableZdr.Gate.Proof.Machine.Extra.ChildDupCheck

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup X86Proofs

/-- The first checked dup2 has branched to the stdout preparation or the error
reporter. Scheduling the same task and delivering network events preserve both destinations. -/
inductive AfterInputDup (tid : Tid) : List Edge → KernelState → Prop where
  | sign {h s u i es} : FirstDupCheck tid h s → KernelData.UserExecution s.external tid →
      s.RIP = 0x40446f → AfterInputDup tid (h ++ [⟨s,.run i,u,es⟩]) u
  | current {h s u pick es} : AfterInputDup tid h s → s.external.current = some pick →
      AfterInputDup tid (h ++ [⟨s,.schedule pick,u,es⟩]) u
  | network {h s u id event es} : AfterInputDup tid h s →
      AfterInputDup tid (h ++ [⟨s,.network id event,u,es⟩]) u

theorem AfterInputDup.state {h s w tid} (span : AfterInputDup tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) :
    ForkMemory s tid ∧ ReadyToStepAt 0 true s ∧ VM.SyscallSetup s ∧ stackPtr s = 0x4479d0 ∧
      (s.RIP = 0x405db1 ∨ s.RIP = 0x404475) ∧ s.regValue .rbx = 0x44e040 ∧ ForkStatusWord h s tid := by
  induction span generalizing w with
  | @sign h s u i es before ref pc =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    exact before.sign other src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
      ref pc (last_segment inv.reached).1
  | @current h s u pick es before selected ih =>
    let e : Edge := ⟨s,.schedule pick,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,ready,setup,stack,pc,base,word⟩ := ih src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.schedule pick) = .next u es := (last_segment inv.reached).1
    have same := (Procs.schedule_current_identity selected step).1
    exact ⟨same ▸ mem,same ▸ ready,same ▸ setup,same ▸ stack,same ▸ pc,same ▸ base,
      word.schedule (prior (pre := h) (e := e) (tail := []) rfl).1 step⟩
  | @network h s u id ev es before ih =>
    let e : Edge := ⟨s,.network id ev,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have src : Invariant installed h s v := by simpa [e] using old
    obtain ⟨mem,ready,setup,stack,pc,base,word⟩ := ih src (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
    have step : Engine.step P s (.network id ev) = .next u es := (last_segment inv.reached).1
    have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external})
      (EngineProjection.network_view step)
    change u = {s with external := u.external} at cpu
    exact ⟨mem.network step,cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ ready,
      cpu ▸ setup.external _,by rw [cpu]; exact stack,by rw [cpu]; exact pc,by rw [cpu]; exact base,word.network step⟩

theorem AfterInputDup.clear {h s w tid} (span : AfterInputDup tid h s) (other : tid ≠ pid1)
    (inv : Invariant installed h s w) (prior : ForkSources h) : ChildSignalClear s tid := by
  induction span generalizing w with
  | @sign h s u i es before ref pc =>
    let e : Edge := ⟨s,.run i,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    exact before.clear_after_sign other (by simpa [e] using old)
      (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut])) ref pc (last_segment inv.reached).1
  | @current h s u picked es before on ih =>
    let e : Edge := ⟨s,.schedule picked,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    have same : u = s := (Procs.schedule_current_identity on (last_segment inv.reached).1).1
    rw [same]
    exact ih (by simpa [e] using old) (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))
  | @network h s u id ev es before ih =>
    let e : Edge := ⟨s,.network id ev,u,es⟩
    obtain ⟨v,old⟩ := inv.prefix h.length e (by simp [e])
    exact (ih (by simpa [e] using old) (fun {pre f tail} cut => prior (tail := tail ++ [e]) (by simp [e,cut]))).of_tasks
      (network_child_tables (last_segment inv.reached).1).1

/-- A live fork/dup row and the reporter entry use only the copied BSS,
the wrapper number at SYSCALL, and the saved status descriptor. -/
theorem dupEntry_operands {s tid p} (ref : KernelData.UserExecution s.external tid)
    (memory : ForkMemory s tid) (setup : VM.SyscallSetup s)
    (pos : s.RIP.toNat ∈ forkDestinations)
    (number : s.RIP = 0x400190 → (s.regValue .rax).toNat = 33)
    (stack : ∀ k : DupCall, s.RIP = k.pc → stackPtr s = 0x4479d0)
    (postStack : s.RIP.toNat = 0x4044bb → stackPtr s = 0x4479d0)
    (base : s.regValue .rbx = 0x44e040) (word : taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    PreExecRunFacts s tid p := by
  have early : SavedOperands s tid p := by
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.before_services)
    · intro r saved loc
      cases Option.some.inj ((resume_live ref).symm.trans saved)
      rcases loc with ⟨_,sys⟩ | ⟨bad,_⟩
      · exact number (BitVec.toNat_inj.mp sys)
      · cases bad
    · intro r saved
      cases Option.some.inj ((resume_live ref).symm.trans saved)
      have table : ∀ n ∈ forkDestinations,
          (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildRun ProvableZdr.Gate.Proof.Extra.ChildTrack.BeforeServices) n := by decide +kernel
      exact table _ pos
  have off : ∀ n ∈ forkDestinations, (n ≠ 0x4044bb → (postBody? n).isSome = false) ∧
      (postCall? (BitVec.ofNat 64 n)).isSome = false ∧ n ≠ 0x405db8 ∧
      (reporterCall? (BitVec.ofNat 64 n)).isSome = false := by decide +kernel
  obtain ⟨body,post,store,reporter⟩ := off _ pos
  have ip : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (by simp)
  rw [ip] at post reporter
  refine ⟨fun _ _ _ => setup,fun _ => early.dupNumber,early.serviceNumbers,early.reporterFd,early.reporterReturn,
    early.markerArgs,early.markerByte,?_,?_,fun _ _ _ => ⟨congrArg BitVec.toNat base,word⟩,
    ⟨?_,fun eq => by rw [post] at eq; contradiction,fun _ => ⟨congrArg BitVec.toNat base,word⟩⟩,
    ⟨fun _ => ⟨congrArg BitVec.toNat base,word⟩,fun eq => (store eq).elim,fun eq => by rw [reporter] at eq; contradiction⟩⟩
  · intro _
    apply memory.access ref _ (.inr rfl)
    intro idx bound
    have : idx = 0 := by omega
    subst idx; decide
  · intro k pc
    have sp : pushAddr s = 0x4479c8 := by rw [pushAddr,stack k pc]; decide
    rw [sp]
    refine ⟨by decide,memory.access ref _ (.inr rfl) ?_⟩
    have inside : ∀ n : Fin 8, Pid1BssAddress (0x4479c8 + n.val) := by decide +kernel
    exact fun n lt => inside ⟨n,lt⟩
  · intro site hit
    by_cases start : s.RIP.toNat = 0x4044bb
    · have access {n} {row : PostBodySite n} (pc : n = 0x4044bb) (found : postBody? n = some row) :
          row.access = .load .rsp 0xc8 := by
        subst n; cases Option.some.inj found; rfl
      rw [access start hit]
      change Readable s.external (stackPtr s + 0xc8) 8
      rw [postStack start]
      refine ⟨by decide,memory.access ref _ (.inl rfl) ?_⟩
      have inside : ∀ n : Fin 8, Pid1BssAddress (0x447a98 + n.val) := by decide +kernel
      exact fun n lt => inside ⟨n,lt⟩
    · have absent := body start
      rw [hit] at absent; contradiction

end ProvableZdr.Gate.Proof.Extra.ChildTrack
