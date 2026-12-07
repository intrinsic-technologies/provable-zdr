import ProvableZdr.Gate.Proof.Sub.Pid1Entries.RequestInputRows
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartFrontB

namespace ProvableZdr.Gate.Proof.Pid1Entries.Request
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup Census CryptoBridge

def Input.label (a : Input) : BitVec 64 := if a.finish then 0x4070e0 else 0x4072c6
def Input.swapped (a : Input) := bswapSpec (BitVec.ofNat 64 a.index)
def Input.lengthWord (a : Input) : BitVec 64 := if a.finish then 19 else 1040

/-- Register values and their inclusive live ranges in the argument prelude. -/
inductive Operand where
  | tag | size | endLabel | reqLabel | label | base | seq | swapped | zero | domain | domainWord | length | savedTag | buffer | keyBase | iv | aadLen | key | aad | data | dataLen

def Operand.location : Operand → Syntax.Reg × Nat × Nat
  | .tag => ⟨.rdx, 0, 19⟩
  | .size => ⟨.rcx, 0, 20⟩
  | .endLabel => ⟨.rsi, 2, 3⟩
  | .reqLabel => ⟨.rax, 3, 3⟩
  | .label => ⟨.rax, 4, 26⟩
  | .base => ⟨.rbx, 5, 22⟩
  | .seq => ⟨.rsi, 5, 5⟩
  | .swapped => ⟨.rsi, 6, 13⟩
  | .zero => ⟨.rdi, 9, 10⟩
  | .domain => ⟨.rdi, 11, 11⟩
  | .domainWord => ⟨.rdi, 12, 12⟩
  | .length => ⟨.r15, 15, 29⟩
  | .savedTag => ⟨.r13, 20, 29⟩
  | .buffer => ⟨.r14, 22, 29⟩
  | .keyBase => ⟨.rbx, 23, 25⟩
  | .iv => ⟨.rsi, 24, 29⟩
  | .aadLen => ⟨.rcx, 25, 29⟩
  | .key => ⟨.rdi, 26, 29⟩
  | .aad => ⟨.rdx, 27, 29⟩
  | .data => ⟨.r8, 28, 29⟩
  | .dataLen => ⟨.r9, 29, 29⟩

def Operand.value (a : Input) : Operand → BitVec 64
  | .tag => BitVec.ofNat 64 a.kind.toNat
  | .size => BitVec.ofNat 64 a.body.size
  | .endLabel => 0x4070e0
  | .reqLabel => 0x4072c6
  | .label => a.label
  | .base => 0x44e040
  | .seq => BitVec.ofNat 64 a.index
  | .swapped => a.swapped
  | .zero => 0
  | .domain => if a.finish then 1 else 0
  | .domainWord => if a.finish then 0x1000000 else 0
  | .length => a.lengthWord
  | .savedTag => BitVec.ofNat 64 a.kind.toNat
  | .buffer => 0x4510c8
  | .keyBase => 0x451060
  | .iv => 0x447bb0
  | .aadLen => 15
  | .key => 0x451060
  | .aad => a.label
  | .data => 0x4510c8
  | .dataLen => a.lengthWord

def Registers (j : Nat) (a : Input) (s : KernelState) : Prop :=
  ∀ f : Operand, f.location.2.1 ≤ j → j ≤ f.location.2.2 → s.regValue f.location.1 = f.value a

def LoWord (a : Input) (s : KernelState) : Prop :=
  ∀ k < 4, Control.gateByte s (0x447bb0 + k) =
    some (storedByte (if a.finish then (0x1000000 : BitVec 32) else 0) k)

def HiWord (a : Input) (s : KernelState) : Prop :=
  ∀ k < 8, Control.gateByte s (0x447bb4 + k) = some (storedByte a.swapped k)

structure Fields (j : Nat) (a : Input) (s : KernelState) : Prop where
  regs : Registers j a s
  kindZF : (1 ≤ j ∧ j ≤ 3 ∨ j = 10) → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = a.finish
  counterZF : j = 7 → a.accepted = true → (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
  lengthCF : j = 18 → (StatusFlags.ofRFLAGS s.RFLAGS).CF = false
  low : 13 ≤ j → LoWord a s
  high : 14 ≤ j → HiWord a s

theorem Fields.initial {a : Input} {s : KernelState}
    (tag : s.regValue .rdx = BitVec.ofNat 64 a.kind.toNat)
    (len : s.regValue .rcx = BitVec.ofNat 64 a.body.size) : Fields 0 a s := by
  refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
  intro f lo hi
  cases f <;> simp [Operand.location,Operand.value] at lo ⊢ <;> assumption

theorem Fields.quiet {j a s u} (view : SameProcessView s u) (old : Fields j a s) : Fields j a u := by
  have eqFlags : u.RFLAGS = s.RFLAGS := (congrArg (fun x : KernelState => x.RFLAGS) view.cpu).trans rfl
  have byte (x : Nat) : Control.gateByte u x = Control.gateByte s x := by
    simp only [Control.gateByte,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]
  exact ⟨fun f lo hi => (Receive.register_view view _).trans (old.regs f lo hi),
    eqFlags ▸ old.kindZF, eqFlags ▸ old.counterZF, eqFlags ▸ old.lengthCF,
    fun lo k hk => (byte _).trans (old.low lo k hk), fun hi k hk => (byte _).trans (old.high hi k hk)⟩

theorem Material.prefixWord {a h s w} (mat : Material a h s) (inv : Invariant installed h s w)
    (sel : Control.selected s) (ok : a.accepted = true) :
    memLoad s.external 0x4510c0 64 = a.swapped := by
  have encoded : a.body.extract 0 8 = Hpke.be 8 a.index := by
    apply Classical.byContradiction
    intro mismatch
    have sz := mat.size
    cases fin : a.finish <;> simp [Input.accepted,fin,openReq,validEnd,mismatch,guard] at ok <;> cases ok
  have bytes := Sub.Pid1OpenSites.Launch.Start.seen_of_bytesAt inv.endpoint.refined.machine sel mat.body
  have small : 8 ≤ a.body.data.toList.length := by
    have sz := mat.size
    change a.body.data.size = _ at sz
    simp only [Array.length_toList]
    split at sz <;> omega
  have bodySize : 8 ≤ a.body.size := by simpa only [Array.length_toList,ByteArray.size] using small
  have word := congrArg (fun b : ByteArray => b.data.toList) encoded
  rw [Sub.Pid1OpenSites.Launch.Start.be_bswap a.index mat.bound] at word
  apply Sub.Pid1OpenSites.Launch.Start.memLoad_of_gateBytes inv.endpoint.refined.machine sel
    (by decide) (by decide) (by decide)
  intro i hi
  change i < 8 at hi
  have get := List.getElem_of_eq word (i := i)
  have same := bytes ⟨i, by omega⟩
  change Control.gateByte s (0x4510c0+i) = some a.body.data.toList[i] at same
  change Control.gateByte s (0x4510c0+i) = some (storedByte a.swapped i)
  rw [same]
  apply congrArg some
  simpa [ByteArray.data_extract,List.extract_eq_take_drop,Input.swapped] using
    (get (by simp [ByteArray.data_extract,List.extract_eq_take_drop]; omega))

end ProvableZdr.Gate.Proof.Pid1Entries.Request
