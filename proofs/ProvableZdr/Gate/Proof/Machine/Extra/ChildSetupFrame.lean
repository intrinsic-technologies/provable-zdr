import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack CallSetup

/-- The session-base register and the four bytes of this fork's status descriptor,
in the live or parked context of the tracked child. -/
def SessionFrame (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop :=
  ∀ r, taskResume? s tid = some r →
    (r.ctx.get .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)

namespace SessionFrame

theorem born {pre f tid p} (birth : Birth pre f tid p) (pending : PendingForkAt f.before) :
    SessionFrame f.after tid p := by
  obtain ⟨call, _, nr, child, hit, phase⟩ := birth.2.2.2.1
  obtain ⟨_, found, issued⟩ := pendingSyscall_lookup call
  have base := (pending _ _ found issued nr).1
  intro r saved
  simp only [taskResume?, hit, Option.bind_some, Option.bind_eq_bind, phase] at saved
  cases Option.some.inj saved
  refine ⟨?_, ?_⟩
  · have keep : (call.entry.complete 0).get .rbx = call.entry.context.get .rbx :=
      Vector.getElem_set_ne (by decide) (by decide) (by decide)
    exact (congrArg BitVec.toNat keep).trans base
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, word, _⟩ := birth
    exact word

theorem transport {s u tid p} (old : SessionFrame s tid p)
    (ctx : ∀ r, taskResume? u tid = some r →
      ∃ q, taskResume? s tid = some q ∧ r.ctx.get .rbx = q.ctx.get .rbx)
    (reads : ∀ r, taskResume? u tid = some r → StatusReads tid s u) :
    SessionFrame u tid p := by
  intro r hr
  obtain ⟨q, hq, same⟩ := ctx r hr
  obtain ⟨base, word⟩ := old q hq
  refine ⟨(congrArg BitVec.toNat same).trans base, fun i hi => ?_⟩
  exact (reads r hr ⟨i, hi⟩).trans (word i hi)

theorem of_live {s u tid p} (old : SessionFrame s tid p) (ref : KernelData.UserExecution s.external tid)
    (saved : taskResume? u tid = some (live u))
    (base : u.regValue .rbx = s.regValue .rbx) (word : StatusReads tid s u) : SessionFrame u tid p := by
  apply old.transport _ (fun _ _ => word)
  intro r hr
  cases Option.some.inj (saved.symm.trans hr)
  exact ⟨_, resume_live ref, base⟩

private theorem body_reads {s u : KernelState} {tid addr site} {i : StepInputs} (found : postBody? addr = some site)
    (sp : s.regValue .rsp = 0x4479d0)
    (written : u.external = (applyWrites s (site.row.effect (attemptState s i.bits)).writes).external) :
    StatusReads tid s u := by
  have mode := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.body_write_class) found written
  cases ac : site.access with
  | reg | load =>
    rw [ac] at mode
    exact StatusReads.same mode
  | store off =>
    rw [ac] at mode
    obtain ⟨member, value, store⟩ := mode
    rw [sp] at store
    have check : ∀ o ∈ (List.range 13).map (fun j => 0x1e0 + 8*j), ∀ n : Fin 8, ∀ j : Fin 4,
        ((0x4479d0 : BitVec 64) + BitVec.ofNat 64 o + BitVec.ofNat 64 n.val).toNat % BackingStore.pageSize ≠
          (0x451094 + j.val) % BackingStore.pageSize := by decide +kernel
    intro j
    apply taskByte_word_apart value store
    intro n
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using check off.toNat member n j

/-- All post-dup straight-line rows preserve RBX. Their writes fall in the argv and
rlimit slots, whose page offsets miss each byte of the status descriptor. -/
theorem body {s u : KernelState} {tid p i es addr site} (found : postBody? addr = some site)
    (frame : SessionFrame s tid p) (path : PathState s tid) (held : Holds rules tid p (.setup 3) s)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr)
    (step : Engine.step P s (.run i) = .next u es) : SessionFrame u tid p := by
  have high : 0x401000 ≤ addr := by
    unfold postBody? at found
    split at found <;> cases found <;> decide
  have sp := path.stack_at ref
  rw [pc, setupSp, ite_eq_right (Nat.not_lt.mpr high)] at sp
  have access := body_access found sp (fun use => (path.regs.live ref).1 (pc ▸ use))
    ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkBody ProvableZdr.Gate.Proof.Sub.ChildExecPath.inside_read)
      path.storage.memory ref)
  obtain ⟨_, ran, _, _, effect, written, _⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  apply frame.of_live ref (live_frame ref (written.trans (applyWrites_byteStores _ _))) _ (body_reads found sp written)
  apply effect.agrees.agree (.reg 3) _ rfl
  unfold postBody? at found
  split at found <;> cases found <;> exact of_decide_eq_true rfl

end SessionFrame
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
