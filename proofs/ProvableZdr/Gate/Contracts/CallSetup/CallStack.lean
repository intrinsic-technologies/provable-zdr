import ProvableZdr.Gate.Proof.Invariant
import LinuxUserProofs.Bridge.Call

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

/-- The continuation and its slot are taken from the caller, before any
callee register or memory effect. Keep the call edge for archive lookup. -/
structure CallFrame where
  edge : Spec.Gate.Edge
  length : Nat

def CallFrame.slot (f : CallFrame) : BitVec 64 := pushAddr f.edge.before
def CallFrame.continuation (f : CallFrame) : BitVec 64 :=
  BitVec.add (n := 64) f.edge.before.RIP (BitVec.ofNat 64 f.length)

private def opcode (pc i : Nat) := Qemu.image.byte (0x23000 + (pc - 0x400000) + i)

/-- The three near CALL encodings present at reached gate instruction boundaries. -/
def gateCallLength (pc : Nat) : Option Nat := do
  guard (ReleasePC.reached pc)
  if opcode pc 0 == 0xe8 then some 5
  else if opcode pc 0 == 0xff && opcode pc 1 == 0x15 then some 6
  else if opcode pc 0 == 0x41 && opcode pc 1 == 0xff && opcode pc 2 == 0xd4 then some 3
  else none

private def returnsToCaller (pc next : Nat) : Bool :=
  if ReleasePC.reached pc then opcode pc 0 == 0xc3 else ReleasePC.reached next

inductive StackChange where
  | push (f : CallFrame)
  | pop
  | retire
  | keep

/-- Failed attempts, peer runs and kernel decisions do not execute a gate
instruction. gate_stop abandons the old stack before installing its cleanup
stack. Crypto internals are opaque until their completed return to the gate. -/
noncomputable def stackChange (e : Spec.Gate.Edge) : StackChange := by
  classical
  exact match e.decision with
  | .run i =>
    if Control.selected e.before ∧ Ordinary pid1 e.before i e.after then
      let pc := e.before.RIP.toNat
      if pc == 0x400083 then .retire
      else match gateCallLength pc with
      | some n => .push ⟨e,n⟩
      | none => if returnsToCaller pc e.after.RIP.toNat then .pop else .keep
    else .keep
  | _ => .keep

/-- At these release instruction boundaries the historical stack is
unchanged for every decision, including an interrupted attempt. -/
def gateKeepsFrames (pc : Nat) : Bool :=
  ReleasePC.reached pc && (pc != 0x400083) && (gateCallLength pc).isNone && (opcode pc 0 != 0xc3)

theorem stackChange_of_keepPC {e : Spec.Gate.Edge} (pc : gateKeepsFrames e.before.RIP.toNat = true) :
    stackChange e = .keep := by
  simp only [gateKeepsFrames,Bool.and_eq_true,Option.isNone_iff_eq_none,bne_iff_ne] at pc
  obtain ⟨⟨⟨reached,reset⟩,call⟩,ret⟩ := pc
  cases d : e.decision <;> simp [stackChange,d,reset,call,returnsToCaller,reached,ret]

/-- Release instruction boundaries that pop an outstanding gate frame. -/
def gatePopsFrame (pc : Nat) : Bool :=
  ReleasePC.reached pc && (pc != 0x400083) && (gateCallLength pc).isNone && (opcode pc 0 == 0xc3)

theorem stackChange_of_retPC {s i u} (sel : Control.selected s) (ran : Ordinary pid1 s i u)
    (pc : gatePopsFrame s.RIP.toNat = true) : stackChange ⟨s,.run i,u,[]⟩ = .pop := by
  simp only [gatePopsFrame,Bool.and_eq_true,Option.isNone_iff_eq_none,bne_iff_ne,beq_iff_eq] at pc
  obtain ⟨⟨⟨marked,retire⟩,call⟩,op⟩ := pc
  simp [stackChange,sel,ran,retire,call,returnsToCaller,marked,op]

theorem stackChange_of_nonrun {e : Spec.Gate.Edge} (quiet : ∀ i, e.decision ≠ .run i) :
    stackChange e = .keep := by
  cases d : e.decision <;> simp only [stackChange,d]
  exact (quiet _ d).elim

def adjustStack (stack : List CallFrame) : StackChange → List CallFrame
  | .push f => f :: stack
  | .pop => stack.tail
  | .retire => []
  | .keep => stack

noncomputable def callStack (h : List Spec.Gate.Edge) : List CallFrame :=
  h.foldl (fun st e => adjustStack st (stackChange e)) []

theorem callStack_snoc (h : List Spec.Gate.Edge) (e : Spec.Gate.Edge) :
    callStack (h ++ [e]) = adjustStack (callStack h) (stackChange e) := by
  simp [callStack, List.foldl_append]

private theorem pushed_edge {e f} (pushed : stackChange e = .push f) :
    f.edge = e ∧ ∃ i, e.decision = .run i ∧ Control.selected e.before ∧
      Ordinary pid1 e.before i e.after ∧ gateCallLength e.before.RIP.toNat = some f.length := by
  classical
  cases d : e.decision <;> simp only [stackChange, d] at pushed
  all_goals try contradiction
  split at pushed <;> try contradiction
  rename_i ran
  split at pushed <;> try contradiction
  split at pushed
  · rename_i len code
    cases pushed
    exact ⟨rfl, _, rfl, ran.1, ran.2, code⟩
  · split at pushed <;> contradiction

/-- Every outstanding frame comes from a completed PID-1 ordinary step at
a release CALL site in this history, including frames suspended across a stack pivot. -/
theorem callStack_origin {h : List Spec.Gate.Edge} {f : CallFrame} (live : f ∈ callStack h) :
    f.edge ∈ h ∧ ∃ i, f.edge.decision = .run i ∧ Control.selected f.edge.before ∧
      Ordinary pid1 f.edge.before i f.edge.after ∧
      gateCallLength f.edge.before.RIP.toNat = some f.length := by
  let origin (h : List Spec.Gate.Edge) (f : CallFrame) := f.edge ∈ h ∧
    ∃ i, f.edge.decision = .run i ∧ Control.selected f.edge.before ∧
      Ordinary pid1 f.edge.before i f.edge.after ∧ gateCallLength f.edge.before.RIP.toNat = some f.length
  have rev (r : List Spec.Gate.Edge) : ∀ f ∈ callStack r.reverse, origin r.reverse f := by
    induction r with
    | nil => simp [callStack]
    | cons e tail ih =>
      intro f mem
      rw [List.reverse_cons, callStack_snoc] at mem
      rw [List.reverse_cons]
      have previous (old : f ∈ callStack tail.reverse) : origin (tail.reverse ++ [e]) f :=
        (ih _ old).imp_left (List.mem_append_left _)
      cases action : stackChange e with
      | keep => exact previous (by simpa only [action, adjustStack] using mem)
      | retire => simp [action, adjustStack] at mem
      | pop =>
        simp only [action, adjustStack] at mem
        exact previous (List.mem_of_mem_tail mem)
      | push g =>
        simp only [action, adjustStack, List.mem_cons] at mem
        rcases mem with rfl | old
        · obtain ⟨source,ran⟩ := pushed_edge action
          unfold origin
          rw [source]
          exact ⟨List.mem_append_right _ List.mem_cons_self, ran⟩
        · exact previous old
  exact (show ∀ f ∈ callStack h, origin h f by simpa only [List.reverse_reverse] using rev h.reverse) f live

end ProvableZdr.Gate.Proof.CallSetup
