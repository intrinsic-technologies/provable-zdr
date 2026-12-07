import ProvableZdr.Gate.Census.Step
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.CallSetup.ImageWipe
import ProvableZdr.Gate.Contracts.Wire.PublicReturnFrames

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census CallSetup

/-- Project only the static transfer and its effect on CALL continuations. -/
inductive GateMove
  | next (destinations : List Nat)
  | call (dest len : Nat)
  | ret
  | unsupported
  deriving DecidableEq

def GateMove.ofKind (pc : Nat) : StepKind → GateMove
  | .ord _ (.fall dst) => .next [dst.toNat]
  | .ord _ (.branch dst fall) => .next (dst.toNat :: fall.toList.map BitVec.toNat)
  | .ord _ (.rep dst) => .next [pc,dst.toNat]
  | .ord (.callPush len) (.callDirect dst) => .call dst.toNat len
  | .ord .retPop .ret => .ret
  | _ => .unsupported

def GateMove.targets (pc : Nat) (stack : List Nat) : GateMove → List (Nat × List Nat)
  | .next ds => ds.map (fun n => (n,stack))
  | .call dst len => [(dst,(pc+len) :: stack)]
  | .ret => stack.head?.toList.map (fun ret => (ret,stack.tail))
  | .unsupported => []

private def gateFrames (fs : List CallFrame) := fs.map (fun f => f.continuation.toNat)

private def repeatPairs : List (Nat × Nat) :=
  [(0x40003b,0x40003e),(0x40005a,0x40005c),(0x40006d,0x40006f),(0x400080,0x400082)]

def routeSyntax (pc : Nat) : StepKind → Bool
  | .ord _ (.rep dst) => gateKeepsFrames pc && (pc,dst.toNat) ∈ repeatPairs
  | .ord _ (.fall _) | .ord _ (.branch _ _) => gateKeepsFrames pc
  | .ord (.callPush len) (.callDirect _) => pc + len < 2^64
  | .ord .retPop .ret => 0x400000 ≤ pc && pc < 0x407000 && Qemu.image.byte (0x23000 + (pc-0x400000)) == 0xc3
  | _ => false

private theorem repeat_step {h s w i u es dst} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : (s.RIP.toNat,dst) ∈ repeatPairs)
    (step : Engine.step P s (.run i) = .next u es) : u.RIP.toNat = s.RIP.toNat ∨ u.RIP.toNat = dst := by
  simp only [repeatPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pc
  rcases pc with ⟨addr,rfl⟩ | ⟨addr,rfl⟩ | ⟨addr,rfl⟩ | ⟨addr,rfl⟩
  · have atPC : s.RIP = 0x40003b := BitVec.toNat_inj.mp addr
    rcases (Receive.record_stosq_step inv.endpoint.refined.machine sel atPC step).2 with stay | next
    · exact .inl (congrArg BitVec.toNat (stay.trans atPC.symm))
    · exact .inr (congrArg BitVec.toNat next)
  all_goals
    first
    | have atPC : s.RIP = 0x40005a := BitVec.toNat_inj.mp addr
      obtain ⟨ip,_,_,_,_⟩ := image_wipe_run inv.endpoint.refined.machine sel .p256 (by decide) atPC step
    | have atPC : s.RIP = 0x40006d := BitVec.toNat_inj.mp addr
      obtain ⟨ip,_,_,_,_⟩ := image_wipe_run inv.endpoint.refined.machine sel .hkdf (by decide) atPC step
    | have atPC : s.RIP = 0x400080 := BitVec.toNat_inj.mp addr
      obtain ⟨ip,_,_,_,_⟩ := image_wipe_run inv.endpoint.refined.machine sel .aes (by decide) atPC step
    rcases ip with stay | next
    · exact .inl (congrArg BitVec.toNat stay)
    · right; rw [next,atPC]; rfl

/-- Realize an abstract route on PID 1's own saved stack, including REP
iterations and a RET whose eight bytes come from the aligned frame. -/
theorem gate_route_step {h s w i u es kind stack}
    (live : Coverage.Pid1LiveFramesOwn) (aligned : Receive.Pid1RetAlignedOwn)
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (before : stack <+: (callStack h).map (fun f => f.continuation.toNat))
    (row : StepSpec s.RIP kind) (valid : routeSyntax s.RIP.toNat kind = true)
    (targets : ((GateMove.ofKind s.RIP.toNat kind).targets s.RIP.toNat stack).isEmpty = false)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ ∃ known,
      (u.RIP.toNat,known) ∈ (GateMove.ofKind s.RIP.toNat kind).targets s.RIP.toNat stack ∧
        known <+: (callStack (h ++ [⟨s,.run i,u,es⟩])).map (fun f => f.continuation.toNat) := by
  let e := Edge.mk s (.run i) u es
  have result := row inv sel rfl step
  have unchanged (pcs : List Nat) (wherePC : u.RIP.toNat ∈ pcs) (tables : Pid1Phase.RunRow s u)
      (keep : gateKeepsFrames s.RIP.toNat = true) :
      Control.selected u ∧ ∃ known, (u.RIP.toNat,known) ∈ GateMove.targets s.RIP.toNat stack (.next pcs) ∧
        known <+: gateFrames (callStack (h ++ [e])) := by
    refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,stack,List.mem_map.mpr ⟨_,wherePC,rfl⟩,?_⟩
    rw [callStack_snoc,stackChange_of_keepPC (e := e) keep]
    exact before
  cases kind with
  | sys => contradiction
  | ord se np =>
    obtain ⟨tables,seHolds,ip⟩ := result
    cases np with
    | fall dst => exact unchanged _ (by simp [ip.1]) tables valid
    | branch dst fall =>
      apply unchanged _ _ tables valid
      rcases ip.2.2.2.2 with jump | ⟨pc,h,rip,_⟩
      · simp [jump]
      · simp [h,rip]
    | rep dst =>
      have pr := Bool.and_eq_true_iff.mp valid
      apply unchanged _ _ tables pr.1
      rcases repeat_step inv sel (of_decide_eq_true pr.2) step with stay | next
      · simp [stay]
      · simp [next]
    | callDirect dst =>
      cases se <;> try contradiction
      rename_i len
      obtain ⟨_,push⟩ := seHolds
      have back : (⟨e,len⟩ : CallFrame).continuation.toNat = s.RIP.toNat + len := by
        change (s.RIP.toNat + len % 2^64) % 2^64 = _
        have small : s.RIP.toNat + len < 2^64 := of_decide_eq_true valid
        rw [Nat.mod_eq_of_lt (show len < 2^64 by omega),Nat.mod_eq_of_lt small]
      refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,(s.RIP.toNat+len)::stack,?_,?_⟩
      · simp [GateMove.ofKind,GateMove.targets,ip.1]
      · rw [callStack_snoc,push]
        change (s.RIP.toNat+len)::stack <+: (⟨e,len⟩ : CallFrame).continuation.toNat :: _
        exact List.cons_prefix_cons.mpr ⟨back.symm,before⟩
    | ret =>
      cases se <;> try contradiction
      cases stack with
      | nil => contradiction
      | cons addr known =>
        simp only [routeSyntax,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
        obtain ⟨f,tail,head,slot⟩ := aligned inv sel valid.1.1 valid.1.2 valid.2
        have top := (live inv f (head ▸ List.mem_cons_self)).stackTop_eq sel slot
        rw [head] at before
        obtain ⟨same,rest⟩ := List.cons_prefix_cons.mp before
        refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,known,?_,?_⟩
        · simp [GateMove.ofKind,GateMove.targets,ip.2,top,same]
        · rw [callStack_snoc,seHolds.2,head]
          exact rest
    | callIndirect _ | switch _ => cases se <;> contradiction

end ProvableZdr.Gate.Proof
