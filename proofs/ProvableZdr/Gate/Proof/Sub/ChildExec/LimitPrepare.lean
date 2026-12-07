import ProvableZdr.Gate.Proof.Sub.ChildExec.LimitTransport

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

inductive PrepOp | asImm | dataImm | store (c : LimitCall) (second : Bool) | lea (c : LimitCall) | resource (c : LimitCall)

def PrepOp.pc : PrepOp → Nat
  | .asImm => 0x404594 | .dataImm => 0x4045c9
  | .store c b => c.storePc b | .lea c => c.lea | .resource c => c.loadId

def PrepOp.next : PrepOp → Nat
  | .asImm => LimitCall.addressSpace.storePc false | .dataImm => LimitCall.data.storePc false
  | .store c false => c.storePc true | .store c true => c.lea | .lea c => c.loadId | .resource c => c.pc.toNat

private theorem word_repr {s c} (h : SourceWord (live s) c) : word c s = BitVec.ofNat 64 (value c) := by
  cases c <;> first | rfl | exact h

theorem prep_step {s u tid p i es} (op : PrepOp) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (old : Row s tid (live s)) (pc : s.RIP.toNat = op.pc) (target : u.RIP.toNat = op.next)
    (step : Engine.step P s (.run i) = .next u es) : Row u tid (live u) := by
  have ip : (live u).pc = op.next := target
  have before : (live s).pc = op.pc := pc
  cases op with
  | asImm | dataImm =>
    all_goals
      apply Row.bodyOnly (by rw [ip]; rfl)
      first
        | exact (movabs .addressSpace path held ref (.inl ⟨rfl,pc⟩) step).1
        | exact (movabs .data path held ref (.inr ⟨rfl,pc⟩) step).1
  | store c second =>
    have repr : (BitVec.ofNat 64 (value c)).toNat = value c := by cases c <;> rfl
    cases second with
    | false =>
      have ready : SourceWord (live s) c := by
        cases c <;> first | trivial | exact old.body _ .first (by rw [before]; rfl)
      obtain ⟨bytes,rax⟩ := stored c false path held ref pc step
      rw [word_repr ready,repr] at bytes
      apply Row.bodyOnly (c := c) (st := .second) (by rw [ip]; cases c <;> rfl)
      refine ⟨?_,bytes⟩
      cases c <;> first | trivial | exact rax.trans ready
    | true =>
      have ready := old.body c .second (by rw [before]; cases c <;> rfl)
      apply Row.bodyOnly (c := c) (st := .lea) (by rw [ip]; cases c <;> rfl)
      exact pair_after_store c path held ref pc step (word_repr ready.1) ready.2
  | lea c =>
    have ready := old.body c .lea (by rw [before]; cases c <;> rfl)
    obtain ⟨_,ran,_,_,same,_,ptr⟩ := limit_pair_lea c held ref (user_execution_lookup ref)
      (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    have sp : s.regValue .rsp = 0x4479d0 := by
      change stackPtr s = _
      rw [path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> decide)]
    apply Row.bodyOnly (c := c) (st := .resource) (by rw [ip]; cases c <;> rfl)
    exact ⟨bytes_transfer (fun _ => by simp only [taskByte,same]) ready,by rw [sp] at ptr; exact ptr⟩
  | resource c =>
    have ready := old.body c .resource (by rw [before]; cases c <;> rfl)
    obtain ⟨_,ran,_,_,same,id,ptr⟩ := limit_resource_mov c held ref (user_execution_lookup ref)
      (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    apply Row.bodyOnly (c := c) (st := .call) (by rw [ip]; cases c <;> rfl)
    exact ⟨bytes_transfer (fun _ => by simp only [taskByte,same]) ready.1,ptr.trans ready.2,id⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
