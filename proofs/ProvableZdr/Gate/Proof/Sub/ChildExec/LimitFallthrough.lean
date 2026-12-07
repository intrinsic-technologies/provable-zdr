import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitPrepare

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def limits : List LimitCall := [.stack,.core,.nofile,.addressSpace,.data]
private def ops : List PrepOp := [.asImm,.dataImm] ++ limits.flatMap fun c =>
  [.store c false,.store c true,.lea c,.resource c]

def offPc (pc : Nat) : Bool := (preparation pc).isNone && !ChildService.limit.wrapper.pcs.contains pc

theorem off_of_check {pc} (off : offPc pc = true) : Off pc := by
  simpa [Off,offPc] using off

private theorem fall_class {addr site} (found : postBody? addr = some site) :
    let next := (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat
    offPc next || ops.any (fun o => o.pc == addr && o.next == next) := by
  unfold postBody? at found
  split at found <;> cases found <;> rfl

/-- The post-dup instruction census singles out the twenty-two operations
that populate the limit buffer or prepare its two call registers. -/
theorem body_rows {s u tid p i es addr site} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Rows s tid) (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : Rows u tid := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,next,_,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have view := live_frame ref (written.trans (CallSetup.applyWrites_byteStores _ _))
  intro r shown
  cases Option.some.inj (view.symm.trans shown)
  rcases Bool.or_eq_true_iff.mp (fall_class found) with away | active
  · apply Row.off
    change Off u.RIP.toNat
    rw [next]
    exact off_of_check away
  · obtain ⟨op,_,matchPc⟩ := List.any_eq_true.mp active
    obtain ⟨atPc,dest⟩ := Bool.and_eq_true_iff.mp matchPc
    exact prep_step op path held ref (old _ (resume_live ref)) (pc.trans (beq_iff_eq.mp atPc).symm)
      ((congrArg BitVec.toNat next).trans (beq_iff_eq.mp dest).symm) step

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
