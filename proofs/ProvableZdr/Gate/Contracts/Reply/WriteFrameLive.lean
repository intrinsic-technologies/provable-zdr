import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.CallSetup.LivePush
import ProvableZdr.Gate.Contracts.CallSetup.WrapperRows
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs.Bridge

/-- The CALL frame remains live through the register moves preceding the write SYSCALL,
including decisions that run other tasks between those moves. -/
theorem write_frame_live {pre xs : List Edge} {s i u}
    (selected : Control.selected s) (call : Ordinary pid1 s i u)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (sites : ∀ e pc, e ∈ xs → parentInstruction e = some pc → pc ∈ writePrelude.sites) :
    (⟨⟨s,.run i,u,[]⟩,5⟩ : CallFrame) ∈ callStack (pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: xs) := by
  have keeps : ∀ e ∈ xs, stackChange e = .keep := by
    intro e member
    cases pc : parentInstruction e with
    | none => exact Coverage.stackChange_of_peer pc
    | some addr =>
      have ok : writePrelude.sites.all (fun p => gateKeepsFrames p.toNat) = true := by decide +kernel
      obtain ⟨_,_,_,ip⟩ := parentInstruction_source pc
      exact stackChange_of_keepPC (ip ▸ List.all_eq_true.mp ok _ (sites e addr member pc))
  let entry : Edge := ⟨s,.run i,u,[]⟩
  have suffix (start : List Edge) (tail : List Edge) (quiet : ∀ e ∈ tail, stackChange e = .keep) :
      callStack (start ++ tail) = callStack start := by
    induction tail generalizing start with
    | nil => simp
    | cons e rest ih =>
      rw [show start ++ e :: rest = (start ++ [e]) ++ rest by simp,
        ih _ (fun x mem => quiet x (List.mem_cons_of_mem _ mem)), callStack_snoc, quiet e List.mem_cons_self]
      rfl
  change (⟨entry,5⟩ : CallFrame) ∈ callStack (pre ++ entry :: xs)
  rw [show pre ++ entry :: xs = (pre ++ [entry]) ++ xs by simp, suffix _ _ keeps,
    callStack_push selected call direct]
  exact List.mem_cons_self

end ProvableZdr.Gate.Contracts.Reply
