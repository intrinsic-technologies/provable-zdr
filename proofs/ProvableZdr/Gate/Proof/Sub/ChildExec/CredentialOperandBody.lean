import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandRows

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

theorem OperandRow.full {r} (all : IdArguments r.ctx) : OperandRow r :=
  ⟨fun _ => all.1,fun _ => ⟨all.1,all.2.1⟩,fun _ => all⟩

private theorem after_load {r} (kind : Setresid.Kind) (pc : r.pc = copyPc kind false)
    (di : r.ctx.get .rdi = 65534) : OperandRow r := by
  have off : copyPc kind false ∉ secondPcs ∧ copyPc kind false ∉ packetPcs := by cases kind <;> decide
  exact ⟨fun _ => di, fun h => (off.1 (pc ▸ h)).elim,fun h => (off.2 (pc ▸ h)).elim⟩

private theorem after_first {r} (kind : Setresid.Kind) (pc : r.pc = copyPc kind true)
    (di : r.ctx.get .rdi = 65534) (si : r.ctx.get .rsi = 65534) : OperandRow r := by
  have off : copyPc kind true ∉ packetPcs := by cases kind <;> decide
  exact ⟨fun _ => di,fun _ => ⟨di,si⟩,fun h => (off (pc ▸ h)).elim⟩

private def idBody : List Nat :=
  [loadPc .group,loadPc .user,copyPc .group false,copyPc .user false,copyPc .group true,copyPc .user true]

private theorem body_off {addr site} (found : postBody? addr = some site) (away : addr ∉ idBody) :
    (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ firstPcs ++ secondPcs ++ packetPcs := by
  unfold postBody? at found
  split at found <;> cases found <;> first | decide +kernel | exact (away (by decide)).elim

/-- Every ordinary post-dup instruction establishes exactly the argument row
at its fallthrough address. This includes the two real field loads and four register copies. -/
theorem body_args {s u tid p i es addr site} (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : OperandRows s tid) (words : ∀ kind, taskBytes s tid (slot kind).toNat (leBytes 8 65534))
    (pc : s.RIP.toNat = addr) (found : postBody? addr = some site)
    (step : Engine.step P s (.run i) = .next u es) : OperandRows u tid := by
  have access := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) found path ref pc
  obtain ⟨_,ran,_,next,_,written,_⟩ := post_body_step site held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc access
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have back := CallSetup.applyWrites_byteStores s (site.row.effect (attemptState s i.bits)).writes
  have before := old _ (resume_live ref)
  intro r hr
  cases Option.some.inj ((live_frame ref (written.trans back)).symm.trans hr)
  by_cases active : addr ∈ idBody
  · simp only [idBody,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals cases Option.some.inj (show some _ = some site from found)
    · exact after_load .group (congrArg BitVec.toNat next) (read_id .group path held ref pc (words _) step)
    · exact after_load .user (congrArg BitVec.toNat next) (read_id .user path held ref pc (words _) step)
    · have ids := first_copy .group path held ref pc (before.first (by change s.RIP.toNat ∈ _; rw [pc]; decide)) step
      exact after_first .group (congrArg BitVec.toNat next) ids.1 ids.2
    · have ids := first_copy .user path held ref pc (before.first (by change s.RIP.toNat ∈ _; rw [pc]; decide)) step
      exact after_first .user (congrArg BitVec.toNat next) ids.1 ids.2
    · have start := before.second (by change s.RIP.toNat ∈ _; rw [pc]; decide)
      exact .full (second_copy .group path held ref pc start.1 start.2 step)
    · have start := before.second (by change s.RIP.toNat ∈ _; rw [pc]; decide)
      exact .full (second_copy .user path held ref pc start.1 start.2 step)
  · apply OperandRow.inactive
    change u.RIP.toNat ∉ _
    rw [next]
    exact body_off found active

end ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialConfig
