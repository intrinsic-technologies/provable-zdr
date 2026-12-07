import ProvableZdr.Gate.Proof.Control
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.RspTable
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Step.StringModel

/-! # Operand guards of the PID-1 gate image (census base)

`BodyOk body`: every `exec` operation of a lifted block either sits at a `residue` PC, or has its
`Lift.Guard` at every state satisfying `Facts` at its address. The mechanical operand forms are
lemmas whose pattern is the generated precondition (`reg_ok`, `rspStore_ok`, `rspLoad_ok`,
`ripStore_ok`, `ripLoad_ok`, `push_ok`, `pop_ok`, `ret_ok`); their arithmetic is closed by the
kernel against the stack-pointer table `Sub.Pid1Stack.rspIn`. `table_ok` runs them over a block
table, matching each operation by the head of its precondition, as a loop.

The residue lists are generated from the lifted image (4,316 `exec` operations: 3,860 mechanical,
456 residue). -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess
open X86Proofs.VM (Body Table)
open X86Proofs.Lift (OpOn)

/-- What every mechanical operand guard reads of an instruction state at `pc`: the RIP, the
stack-pointer interval of `pc`, the gate BSS, and at a `ret` the saved continuation. -/
structure Facts (pc : BitVec 64) (s : KernelState) : Prop where
  rip : s.RIP = pc
  rsp : (Sub.Pid1Stack.rspIn pc.toNat).1 ≤ (s.regValue .rsp).toNat ∧
    (s.regValue .rsp).toNat ≤ (Sub.Pid1Stack.rspIn pc.toNat).2
  read : ∀ (a : BitVec 64) (len : Nat), 0x408000 ≤ a.toNat → a.toNat + len ≤ 0x554728 →
    Readable s.external a len
  write : ∀ (a : BitVec 64) (len : Nat), 0x408000 ≤ a.toNat → a.toNat + len ≤ 0x554728 →
    Writable Img.code s.external a len
  ret : 0x400000 ≤ pc.toNat → pc.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (pc.toNat - 0x400000)) = 0xc3 →
    Readable s.external (stackPtr s) 8 ∧ (stackTop s).toNat < LinuxUserProofs.Memory.userLimit

/-- Pointer stores in `f_400400` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_400400 : List Nat := [
  0x40042e, 0x400487]

/-- Pointer stores in `f_4005f0` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_4005f0 : List Nat := [
  0x400699]

/-- Pointer stores in `f_400980` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_400980 : List Nat := [
  0x400dda, 0x400df2, 0x400df5, 0x400df9, 0x400dfd, 0x400e01, 0x400e05, 0x400e09, 0x400e0d,
  0x400eef, 0x400f07, 0x400f0a, 0x400f0e, 0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22,
  0x40101c, 0x401034, 0x401037, 0x40103b, 0x40103f, 0x401043, 0x401047, 0x40104b, 0x40104f,
  0x401091, 0x401094, 0x401098, 0x40109c, 0x4010a0, 0x4010a4, 0x4010a8, 0x4010ac, 0x4010b0,
  0x4010b4, 0x4010b8, 0x4010bc, 0x4010c0, 0x4010c4, 0x4010c8, 0x4010cc, 0x4010d0, 0x4010d4,
  0x4010d8, 0x4010ff, 0x401117, 0x40111a, 0x40111e, 0x401122, 0x401126, 0x40112a, 0x40112e,
  0x401132]

/-- Pointer stores in `f_4011a0` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_4011a0 : List Nat := [
  0x401270, 0x401280, 0x401283, 0x401287, 0x40128b, 0x40128f, 0x401293, 0x401297, 0x40129b,
  0x4012c5, 0x4012d9, 0x4012e7, 0x4013c0, 0x4013d0, 0x4013d3, 0x4013d7, 0x4013db, 0x4013df,
  0x4013e3, 0x4013e7, 0x4013eb, 0x402976, 0x40297d, 0x402984, 0x40298b, 0x402992, 0x402999,
  0x4029a0, 0x4029a7, 0x4029ae, 0x4029b5, 0x4029bc, 0x4029c3, 0x4029ca, 0x4029d1, 0x4029d8,
  0x4029df, 0x4029e6, 0x4029ed, 0x4029f4, 0x4029fb, 0x402a02, 0x402a09, 0x402a10, 0x402a17,
  0x402a1e, 0x402a25, 0x402a2c, 0x402a33, 0x402a3a, 0x402a41, 0x402a48, 0x402a4f, 0x402a6f,
  0x402a76, 0x402a7d, 0x402a84, 0x402a90, 0x402a9c, 0x402aa8, 0x402ab5, 0x402ac2, 0x402acf,
  0x402adc, 0x402ae9, 0x402af6, 0x402b06, 0x402b16, 0x402b25, 0x402b34, 0x402b43, 0x402b52,
  0x402b5e, 0x402b6a, 0x402b76, 0x402b82, 0x402b8e, 0x402b95, 0x402b9c, 0x402ba3, 0x402baa,
  0x402bb0, 0x402bb6, 0x402bbc, 0x402bc3, 0x402bca, 0x402bd1, 0x402c02, 0x402cd7, 0x402d01,
  0x402d4b, 0x402d52, 0x402d61, 0x402d70, 0x402d77, 0x402e24, 0x4030a5, 0x4030aa, 0x4030af,
  0x4030b4, 0x4030b9, 0x4030be, 0x4030c3, 0x4030c8, 0x403216, 0x403227, 0x40322e, 0x403235,
  0x40323c, 0x403243, 0x40324a, 0x403251, 0x403258, 0x40325f, 0x403266, 0x40326d, 0x403274,
  0x40327b, 0x403282, 0x403289, 0x403290, 0x40329e, 0x4032bb, 0x4032d8, 0x403334, 0x403354,
  0x4033a0, 0x4033a8, 0x4033b0, 0x4033b8, 0x4033c0, 0x4033c8, 0x4033d0, 0x4033f6, 0x4037bc,
  0x4037ca, 0x4037ee, 0x403812, 0x403874, 0x4039a1, 0x403a1a, 0x403a81, 0x403a88, 0x403a99,
  0x403aaa, 0x405d4a, 0x405d59, 0x405d60]

/-- Pointer stores in `f_405e70` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_405e70 : List Nat := [
  0x405e96, 0x405ebc, 0x405ebf, 0x405ed1, 0x405ed5, 0x405f08, 0x405f1e, 0x405fdd, 0x405fe3,
  0x405ff7]

/-- Pointer stores in `f_406010` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_406010 : List Nat := [
  0x406023, 0x406027, 0x40603f, 0x406043, 0x406046]

/-- Pointer stores in `f_406060` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_406060 : List Nat := [
  0x4060a7, 0x4060ad, 0x4060b2, 0x4060da, 0x40628c, 0x406295]

/-- Pointer stores in `f_4062b0` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_4062b0 : List Nat := [
  0x4062e4, 0x4062ea, 0x4062ef, 0x4062f7, 0x4062fd]

/-- Pointer stores in `f_406310` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_406310 : List Nat := [
  0x406348, 0x40634e, 0x406351, 0x406373, 0x406389, 0x40638d, 0x406390]

/-- Pointer stores in `f_4063b0` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_4063b0 : List Nat := [
  0x4063f6]

/-- Pointer stores in `f_406410` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_406410 : List Nat := [
  0x40644d, 0x406451, 0x406482, 0x406486, 0x406494, 0x40649b, 0x4064ca, 0x4064ce, 0x4064f0,
  0x4064f4, 0x406512]

/-- Pointer stores in `f_406520` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_406520 : List Nat := [
  0x406566]

/-- Pointer stores in `f_4065d0` (objects: `pointerStoreAt`, except `0x403a81`–`0x403aaa`). -/
def storeResidue_4065d0 : List Nat := [
  0x4065d6, 0x4065da, 0x4065de, 0x4065e2, 0x4065e6, 0x4065ea, 0x4065ee, 0x4065f2, 0x4065f6,
  0x4065fa, 0x4065fe, 0x406602, 0x406606, 0x40660a, 0x40660e, 0x406612, 0x406616, 0x40661a,
  0x40661e, 0x406622, 0x406626, 0x40662a, 0x40662e, 0x406632, 0x406636, 0x40663a, 0x40663e,
  0x406642, 0x406646, 0x40664a, 0x40664e, 0x406652, 0x406656, 0x40665a, 0x40665e, 0x406662,
  0x406666, 0x40666a, 0x40666e, 0x406672, 0x406676, 0x40667a, 0x40667e, 0x406682, 0x406686,
  0x40668a, 0x40668e, 0x406692, 0x406696, 0x40669a, 0x40669e, 0x4066a2, 0x4066a6, 0x4066aa,
  0x4066ae, 0x4066b2, 0x4066b6, 0x4066ba, 0x4066be, 0x4066c2]

def storeResidue : List Nat :=
  storeResidue_400400 ++ storeResidue_4005f0 ++ storeResidue_400980 ++ storeResidue_4011a0 ++
    storeResidue_405e70 ++ storeResidue_406010 ++ storeResidue_406060 ++ storeResidue_4062b0 ++
    storeResidue_406310 ++ storeResidue_4063b0 ++ storeResidue_406410 ++ storeResidue_406520 ++
    storeResidue_4065d0

/-- Pointer and indexed loads. In `f_400400`. -/
def loadResidue_400400 : List Nat := [
  0x40040e, 0x400484]

/-- Pointer and indexed loads. In `f_4005f0`. -/
def loadResidue_4005f0 : List Nat := [
  0x400696]

/-- Pointer and indexed loads. In `f_4011a0`. -/
def loadResidue_4011a0 : List Nat := [
  0x4011dc, 0x4011e6, 0x401347, 0x4013fd, 0x401561, 0x40156d, 0x401579, 0x40157d, 0x401dc5,
  0x402c68, 0x402cc1, 0x402ceb, 0x402fa9, 0x402fb6, 0x403034, 0x4030ec, 0x4030f0, 0x403115,
  0x4031cb, 0x40320e, 0x403297, 0x4032e4, 0x40331d, 0x403360, 0x4033ef, 0x4036b3, 0x4036b7,
  0x4037c3, 0x4037e7, 0x40380b, 0x4038b9, 0x403910, 0x40398d, 0x403a17, 0x403aa0, 0x40444b,
  0x40445e, 0x4044c3, 0x4044e3, 0x4046a2, 0x404d08, 0x404d14, 0x404d20, 0x404d23, 0x405db1]

/-- Pointer and indexed loads. In `f_405e70`. -/
def loadResidue_405e70 : List Nat := [
  0x405e79, 0x405e7d, 0x405e8a, 0x405e8d, 0x405eff, 0x405f12, 0x405f56, 0x405f88, 0x405fc1,
  0x405fd3]

/-- Pointer and indexed loads. In `f_406010`. -/
def loadResidue_406010 : List Nat := [
  0x406010, 0x406014, 0x40603c]

/-- Pointer and indexed loads. In `f_406060`. -/
def loadResidue_406060 : List Nat := [
  0x406094, 0x406098, 0x4060d3, 0x406120, 0x406149, 0x40614d, 0x406160, 0x406180, 0x4061b3,
  0x4061e2, 0x406242, 0x406264, 0x406274]

/-- Pointer and indexed loads. In `f_406310`. -/
def loadResidue_406310 : List Nat := [
  0x406360, 0x406364, 0x406386]

/-- Pointer and indexed loads. In `f_4063b0`. -/
def loadResidue_4063b0 : List Nat := [
  0x4063d3, 0x4063e1, 0x4063e7]

/-- Pointer and indexed loads. In `f_406410`. -/
def loadResidue_406410 : List Nat := [
  0x40641a, 0x40641e, 0x406430, 0x406440, 0x40644a, 0x406461, 0x406471, 0x40647f, 0x406491,
  0x4064ab, 0x4064bb, 0x4064c7, 0x4064d5, 0x4064d9, 0x4064ed]

/-- Pointer and indexed loads. In `f_406520`. -/
def loadResidue_406520 : List Nat := [
  0x406543, 0x406551, 0x406557]

/-- Pointer and indexed loads. In `f_4065d0`. -/
def loadResidue_4065d0 : List Nat := [
  0x4065d0]

/-- Pointer and indexed loads. In `f_406720`. -/
def loadResidue_406720 : List Nat := [
  0x406750, 0x406754, 0x406759, 0x40675d]

/-- Pointer and indexed loads. In `f_406820`. -/
def loadResidue_406820 : List Nat := [
  0x406840, 0x406844, 0x406880, 0x406884, 0x4068c0, 0x4068c5, 0x4068eb, 0x4068ee]

def loadResidue : List Nat :=
  loadResidue_400400 ++ loadResidue_4005f0 ++ loadResidue_4011a0 ++ loadResidue_405e70 ++
    loadResidue_406010 ++ loadResidue_406060 ++ loadResidue_406310 ++ loadResidue_4063b0 ++
    loadResidue_406410 ++ loadResidue_406520 ++ loadResidue_4065d0 ++ loadResidue_406720 ++
    loadResidue_406820

/-- Indirect calls and jumps (`GoesTo`, jump tables). In `f_400980`. -/
def indirectResidue_400980 : List Nat := [
  0x400bd7, 0x400c02, 0x400d21]

/-- Indirect calls and jumps (`GoesTo`, jump tables). In `f_4011a0`. -/
def indirectResidue_4011a0 : List Nat := [
  0x4011c0, 0x40194a, 0x401bed, 0x401c08, 0x401f30, 0x40267c, 0x402bfc, 0x402c62, 0x402d35,
  0x402d90, 0x40309a, 0x40313f, 0x4031bd, 0x40342c, 0x403444, 0x40390a]

/-- Indirect calls and jumps (`GoesTo`, jump tables). In `f_405e70`. -/
def indirectResidue_405e70 : List Nat := [
  0x405ef2]

/-- Indirect calls and jumps (`GoesTo`, jump tables). In `f_4063b0`. -/
def indirectResidue_4063b0 : List Nat := [
  0x4063f0]

/-- Indirect calls and jumps (`GoesTo`, jump tables). In `f_406520`. -/
def indirectResidue_406520 : List Nat := [
  0x406560]

def indirectResidue : List Nat :=
  indirectResidue_400980 ++ indirectResidue_4011a0 ++ indirectResidue_405e70 ++
    indirectResidue_4063b0 ++ indirectResidue_406520

/-- REP string operations. In `f_400014`. -/
def repResidue_400014 : List Nat := [
  0x40003b]

/-- REP string operations. In `f_400047`. -/
def repResidue_400047 : List Nat := [
  0x40005a, 0x40006d, 0x400080]

/-- REP string operations. In `f_400083`. -/
def repResidue_400083 : List Nat := [
  0x4000a7]

/-- REP string operations. In `f_4066d0`. -/
def repResidue_4066d0 : List Nat := [
  0x406704, 0x406709, 0x40670f]

/-- REP string operations. In `f_4067f0`. -/
def repResidue_4067f0 : List Nat := [
  0x406807, 0x406813, 0x40681c]

def repResidue : List Nat :=
  repResidue_400014 ++ repResidue_400047 ++ repResidue_400083 ++ repResidue_4066d0 ++
    repResidue_4067f0

/-- The PCs whose operand guard is not mechanical: the four groups above. -/
def residue : List Nat := storeResidue ++ loadResidue ++ indirectResidue ++ repResidue

def OpOk {k : Nat} : OpOn KernelData k → Prop
  | .exec addr pre eff _ => addr.toNat ∈ residue ∨
      ∀ s, Facts addr s → X86Proofs.Lift.Guard Img.code pre eff s s.external
  | _ => True

def BodyOk : {n : Nat} → Body KernelData n → Prop
  | _, .terminate _ => True
  | _, .letOp op _ rest => OpOk op ∧ BodyOk rest

theorem bodyOk_letOp {n arity : Nat} {op : OpOn KernelData arity} {operands : Vector (Fin n) arity}
    {rest : Body KernelData (n + 1)} (h : OpOk op) (t : BodyOk rest) :
    BodyOk (.letOp op operands rest) := by
  rw [BodyOk]; exact ⟨h, t⟩

theorem guards_of_bodyOk {pc : BitVec 64} {s : KernelState} (out : pc.toNat ∉ residue)
    (f : Facts pc s) : ∀ {n : Nat} (body : Body KernelData n), BodyOk body → Control.guards pc s body
  | _, .terminate _, _ => trivial
  | _, .letOp op _ rest, ok => by
    rw [BodyOk] at ok
    obtain ⟨hop, hrest⟩ := ok
    refine ⟨?_, guards_of_bodyOk out f rest hrest⟩
    cases op with
    | exec addr pre eff reads =>
      intro e
      subst e
      rcases hop with r | g
      · exact absurd r out
      · exact g s f
    | _ => trivial

/-! ## Operand forms -/

theorem noMem_of_all {cs : List Component} (h : (cs.all fun c => !c.isMem) = true) :
    ∀ c ∈ cs, ∀ x, ¬ c.Covers x := by
  intro c mem x cover
  have hc := List.all_eq_true.mp h c mem
  cases c with
  | mem addr len => simp [Component.isMem] at hc
  | _ => exact cover

theorem storeEffect_mem {p : BitVec 64} {len n : Nat} {addr : KernelState → BitVec 64}
    {v : KernelState → BitVec n} {s : KernelState} :
    (storeEffect p len addr v s).components.filter Component.isMem = [.mem (addr s) (n / 8)] := by
  rw [storeEffect_components]
  rfl

theorem reg_ok {addr : BitVec 64} {eff : KernelState → X86Proofs.Effect} {reads : List X86Proofs.Lift.Reg}
    (noMem : ∀ s : KernelState, ((eff s).components.all fun c => !c.isMem) = true) :
    OpOk (OpOn.exec addr (fun s => s.RIP = addr) eff reads) :=
  .inr fun s f => ⟨f.rip, X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all (noMem s))⟩

theorem rsp_disp {pc : BitVec 64} {s : KernelState} (f : Facts pc s) (d : Disp) (w : Nat)
    (fits : decide (0x408000 ≤ (Sub.Pid1Stack.rspIn pc.toNat).1 + d.value.toNat ∧
      (Sub.Pid1Stack.rspIn pc.toNat).2 + d.value.toNat + w ≤ 0x554728) = true) :
    0x408000 ≤ (s.regValue .rsp + d.value).toNat ∧ (s.regValue .rsp + d.value).toNat + w ≤ 0x554728 := by
  have b := f.rsp
  have ok := of_decide_eq_true fits
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

theorem rspStore_ok {addr : BitVec 64} {d : Disp} {L w : Nat} {eff : KernelState → X86Proofs.Effect}
    {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408000 ≤ (Sub.Pid1Stack.rspIn addr.toNat).1 + d.value.toNat ∧
      (Sub.Pid1Stack.rspIn addr.toNat).2 + d.value.toNat + w ≤ 0x554728) = true)
    (comps : ∀ s : KernelState, (eff s).components.filter Component.isMem =
      [.mem (AddrMode.addr (.sib 4 none 0 d) s (addr + BitVec.ofNat 64 L)) w]) :
    OpOk (OpOn.exec addr (ForAllInputs (DataStorePre addr
      (fun s => AddrMode.addr (.sib 4 none 0 d) s (addr + BitVec.ofNat 64 L)) w)) eff reads) := by
  refine .inr fun s f => ?_
  have b := rsp_disp f d w fits
  have W := f.write _ w b.1 b.2
  exact ⟨(forAllInputs_dataStorePre f.rip).2 ⟨W.1, W.2.1⟩, (writesOk_store_iff (comps s)).2 W.2.2⟩

theorem rspLoad_ok {addr : BitVec 64} {d : Disp} {L w : Nat} {eff : KernelState → X86Proofs.Effect}
    {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408000 ≤ (Sub.Pid1Stack.rspIn addr.toNat).1 + d.value.toNat ∧
      (Sub.Pid1Stack.rspIn addr.toNat).2 + d.value.toNat + w ≤ 0x554728) = true)
    (noMem : ∀ s : KernelState, ((eff s).components.all fun c => !c.isMem) = true) :
    OpOk (OpOn.exec addr (ForAllInputs (DataLoadPre addr
      (fun s => AddrMode.addr (.sib 4 none 0 d) s (addr + BitVec.ofNat 64 L)) w)) eff reads) := by
  refine .inr fun s f => ?_
  have b := rsp_disp f d w fits
  exact ⟨(forAllInputs_dataLoadPre f.rip).2 (f.read _ w b.1 b.2),
    X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all (noMem s))⟩

theorem ripStore_ok {addr : BitVec 64} {r : BitVec 32} {L w : Nat} {eff : KernelState → X86Proofs.Effect}
    {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408000 ≤ (addr + BitVec.ofNat 64 L + r.signExtend 64).toNat ∧
      (addr + BitVec.ofNat 64 L + r.signExtend 64).toNat + w ≤ 0x554728) = true)
    (comps : ∀ s : KernelState, (eff s).components.filter Component.isMem =
      [.mem (AddrMode.addr (.rip r) s (addr + BitVec.ofNat 64 L)) w]) :
    OpOk (OpOn.exec addr (ForAllInputs (DataStorePre addr
      (fun s => AddrMode.addr (.rip r) s (addr + BitVec.ofNat 64 L)) w)) eff reads) := by
  refine .inr fun s f => ?_
  have b := of_decide_eq_true fits
  have W := f.write _ w b.1 b.2
  exact ⟨(forAllInputs_dataStorePre f.rip).2 ⟨W.1, W.2.1⟩, (writesOk_store_iff (comps s)).2 W.2.2⟩

theorem ripLoad_ok {addr : BitVec 64} {r : BitVec 32} {L w : Nat} {eff : KernelState → X86Proofs.Effect}
    {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408000 ≤ (addr + BitVec.ofNat 64 L + r.signExtend 64).toNat ∧
      (addr + BitVec.ofNat 64 L + r.signExtend 64).toNat + w ≤ 0x554728) = true)
    (noMem : ∀ s : KernelState, ((eff s).components.all fun c => !c.isMem) = true) :
    OpOk (OpOn.exec addr (ForAllInputs (DataLoadPre addr
      (fun s => AddrMode.addr (.rip r) s (addr + BitVec.ofNat 64 L)) w)) eff reads) := by
  refine .inr fun s f => ?_
  have b := of_decide_eq_true fits
  exact ⟨(forAllInputs_dataLoadPre f.rip).2 (f.read _ w b.1 b.2),
    X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all (noMem s))⟩

theorem push_ok {addr : BitVec 64} {eff : KernelState → X86Proofs.Effect} {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408008 ≤ (Sub.Pid1Stack.rspIn addr.toNat).1 ∧
      (Sub.Pid1Stack.rspIn addr.toNat).2 ≤ 0x554728) = true)
    (comps : ∀ s : KernelState, (eff s).components.filter Component.isMem = [.mem (pushAddr s) 8]) :
    OpOk (OpOn.exec addr (ForAllInputs (DataPushPre addr)) eff reads) := by
  refine .inr fun s f => ?_
  have b := f.rsp
  have ok := of_decide_eq_true fits
  have e : (pushAddr s).toNat = (s.regValue .rsp).toNat - 8 := by
    change (s.regValue .rsp - 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have W := f.write (pushAddr s) 8 (by omega) (by omega)
  exact ⟨(forAllInputs_dataStorePre f.rip).2 ⟨W.1, W.2.1⟩, (writesOk_store_iff (comps s)).2 W.2.2⟩

theorem pop_ok {addr : BitVec 64} {eff : KernelState → X86Proofs.Effect} {reads : List X86Proofs.Lift.Reg}
    (fits : decide (0x408000 ≤ (Sub.Pid1Stack.rspIn addr.toNat).1 ∧
      (Sub.Pid1Stack.rspIn addr.toNat).2 + 8 ≤ 0x554728) = true)
    (noMem : ∀ s : KernelState, ((eff s).components.all fun c => !c.isMem) = true) :
    OpOk (OpOn.exec addr (ForAllInputs (DataPopPre addr)) eff reads) := by
  refine .inr fun s f => ?_
  have b := f.rsp
  have ok := of_decide_eq_true fits
  exact ⟨(forAllInputs_dataLoadPre f.rip).2 (f.read (stackPtr s) 8 (by change _ ≤ (s.regValue .rsp).toNat; omega)
      (by change (s.regValue .rsp).toNat + 8 ≤ _; omega)),
    X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all (noMem s))⟩

theorem ret_ok {addr : BitVec 64} {reads : List X86Proofs.Lift.Reg}
    (site : decide (0x400000 ≤ addr.toNat ∧ addr.toNat < 0x407000 ∧
      Qemu.image.byte (0x23000 + (addr.toNat - 0x400000)) = 0xc3) = true) :
    OpOk (OpOn.exec addr (ForAllInputs (DataRetPre addr)) retEffect reads) := by
  refine .inr fun s f => ?_
  have ok := of_decide_eq_true site
  obtain ⟨read, low⟩ := f.ret ok.1 ok.2.1 ok.2.2
  exact ⟨(forAllInputs_dataRetPre f.rip).2 ⟨read, by change (stackTop s).toNat < _; exact low⟩,
    X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all (by rfl))⟩

def TableAll {α : Type} (P : α → Prop) : Table α → Prop
  | .nil => True
  | .node v l r => P v ∧ TableAll P l ∧ TableAll P r

theorem tableAll_nil {α : Type} {P : α → Prop} : TableAll P .nil := trivial

theorem tableAll_node {α : Type} {P : α → Prop} {v : α} {l r : Table α} (hv : P v) (hl : TableAll P l)
    (hr : TableAll P r) : TableAll P (.node v l r) := by
  rw [TableAll]; exact ⟨hv, hl, hr⟩

theorem TableAll.get {α : Type} {P : α → Prop} :
    ∀ {t : Table α} {k : Nat} {x : α}, TableAll P t → t.get? k = some x → P x
  | .nil, _, _, _, found => nomatch found
  | .node v l r, 0, x, all, found => by
    rw [TableAll] at all
    cases Option.some.inj found
    exact all.1
  | .node v l r, k + 1, x, all, found => by
    rw [TableAll] at all
    unfold Table.get? at found
    split at found
    · exact TableAll.get all.2.1 found
    · exact TableAll.get all.2.2 found

open Lean Meta Elab Tactic in
/-- The operand form of an `exec` precondition: the head of the data precondition, and for a load or
store the head and base register of its address mode. -/
def preForm (pre : Expr) : MetaM String := do
  let pre ← instantiateMVars pre
  if pre.isLambda then return "reg"
  let fn := pre.getAppFn.constName?.getD .anonymous
  if fn == ``ForAllInputs then
    let inner := pre.appArg!
    let body ← lambdaTelescope inner fun _ b => pure b
    let head := body.getAppFn.constName?.getD .anonymous
    if head == ``DataStorePre || head == ``DataLoadPre then
      let af := body.getAppArgs[body.getAppNumArgs - 2]!
      let am ← lambdaTelescope af fun _ b => pure (b.getAppArgs.find? (fun a => a.getAppFn.isConstOf ``AddrMode.sib || a.getAppFn.isConstOf ``AddrMode.rip || a.getAppFn.isConstOf ``AddrMode.base || a.getAppFn.isConstOf ``AddrMode.abs))
      let tag := if head == ``DataStorePre then "store" else "load"
      match am with
      | some a =>
        if a.getAppFn.isConstOf ``AddrMode.rip then return tag ++ ":rip"
        if a.getAppFn.isConstOf ``AddrMode.sib && a.getAppArgs[1]!.getAppFn.isConstOf ``Option.none then
          return tag ++ ":rsp"
        return tag ++ ":other"
      | none => return tag ++ ":other"
    return head.toString
  return fn.toString

open Lean Meta Elab Tactic in
def opTactic (form : String) : TacticM Unit := do
  match form with
  | "reg" => evalTactic (← `(tactic| exact reg_ok (fun s => by rfl)))
  | "store:rsp" => evalTactic (← `(tactic| exact rspStore_ok (by decide +kernel) (fun s => storeEffect_mem)))
  | "load:rsp" => evalTactic (← `(tactic| exact rspLoad_ok (by decide +kernel) (fun s => by rfl)))
  | "store:rip" => evalTactic (← `(tactic| exact ripStore_ok (by decide +kernel) (fun s => storeEffect_mem)))
  | "load:rip" => evalTactic (← `(tactic| exact ripLoad_ok (by decide +kernel) (fun s => by rfl)))
  | "X86Proofs.DataPushPre" => evalTactic (← `(tactic| exact push_ok (by decide +kernel)
      (fun s => by simp only [pushR64Effect_components, pushEffect_components]; rfl)))
  | "X86Proofs.DataPopPre" => evalTactic (← `(tactic| exact pop_ok (by decide +kernel) (fun s => by rfl)))
  | "X86Proofs.DataRetPre" => evalTactic (← `(tactic| exact ret_ok (by decide +kernel)))
  | _ => throwError "no mechanical form"

open Lean Meta Elab Tactic in
/-- Every block of a block table, operation by operation, as a loop (no recursion depth). An
operation is matched by its precondition's form; one outside the mechanical forms must be listed
in `residue`. With `census_log`, a failure is reported and admitted so one run lists them all. -/
def tableLoop : TacticM Unit := do
  repeat
    let gs ← getGoals
    match gs with
    | [] => break
    | g :: _ =>
      let ty ← instantiateMVars (← g.getType)
      let head := ty.getAppFn.constName?.getD .anonymous
      if head == ``TableAll then
        evalTactic (← `(tactic| first | exact tableAll_nil | refine tableAll_node ?_ ?_ ?_))
      else if head == ``BodyOk then
        evalTactic (← `(tactic| first | exact trivial | refine bodyOk_letOp ?_ ?_))
      else if head == ``OpOk then
        let op := ty.appArg!
        if !op.getAppFn.isConstOf ``X86Proofs.Lift.OpOn.exec then
          evalTactic (← `(tactic| exact trivial))
        else
          let args := op.getAppArgs
          let pre := args[args.size - 3]!
          let form ← preForm pre
          let attempt : TacticM Unit := Term.withoutErrToSorry do
            try opTactic form
            catch e1 =>
              try evalTactic (← `(tactic| exact .inl (by decide +kernel)))
              catch _ => throwError "{form}: {e1.toMessageData}"
          attempt
      else throwError "table_ok: unexpected goal {ty}"

elab "table_ok" : tactic => tableLoop

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
