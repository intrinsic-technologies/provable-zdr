import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.LedgerRow
import ProvableZdr.Gate.Proof.Sub.Kept.PipeLoopAtSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc

/-! # The operand of each session descriptor close -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs
open X86 X86Proofs CallSetup Census Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

inductive WordClose where
  | requestLoop | stopLoop | stopFile | weightsFile | inputWrite | inputRead | outputWrite | markerWrite | overflowLoop
  deriving DecidableEq

namespace WordClose

def load : WordClose → Nat
  | .requestLoop => 0x400484
  | .stopLoop => 0x400696
  | .stopFile => 0x4006e1
  | .weightsFile => 0x403297
  | .inputWrite => 0x4033ef
  | .inputRead => 0x4037c3
  | .outputWrite => 0x4037e7
  | .markerWrite => 0x40380b
  | .overflowLoop => 0x403a17

def reset : WordClose → Nat
  | .requestLoop => 0x400487
  | .stopLoop => 0x400699
  | .stopFile => 0x4006e8
  | .weightsFile => 0x40329e
  | .inputWrite => 0x4033f6
  | .inputRead => 0x4037ca
  | .outputWrite => 0x4037ee
  | .markerWrite => 0x403812
  | .overflowLoop => 0x403a1a

def caller : WordClose → Nat
  | .requestLoop => 0x4004c7
  | .stopLoop => 0x4006a7
  | .stopFile => 0x4006f7
  | .weightsFile => 0x4032ad
  | .inputWrite => 0x403409
  | .inputRead => 0x4037d9
  | .outputWrite => 0x4037fd
  | .markerWrite => 0x403821
  | .overflowLoop => 0x403a28

private def row (c : WordClose) : Row where
  anchors := [Span.at c.load]
  live := ⟨0x400220,0x400232,[c.caller]⟩ ::
    (if c = .requestLoop then [⟨0x400487,0x400490,[]⟩,⟨0x4004c4,0x4004c7,[]⟩]
     else [⟨c.reset,c.caller,[]⟩])
  regs := [.rdi]

private theorem closed (c : WordClose) : c.row.closed = true := by cases c <;> kept_closed row

/-- The three pipe arrays are consecutive dwords, followed separately by the model fd. -/
def SlotAddress (a : BitVec 64) : Prop :=
  a = 0x5510dc ∨ ∃ n < 6, a.toNat = 0x451080 + 4*n

/-- The effective address is shared by the load and its following clear. -/
def address (c : WordClose) (s : KernelState) : BitVec 64 :=
  match c with
  | .requestLoop | .stopLoop | .overflowLoop => s.regValue .rax
  | .stopFile => 0x5510dc
  | .weightsFile => s.regValue .rbx + 0x10309c
  | .inputWrite => s.regValue .rbx + 0x3044
  | .inputRead => s.regValue .rbx + 0x3040
  | .outputWrite => s.regValue .rbx + 0x304c
  | .markerWrite => s.regValue .rbx + 0x3054

/-- Which word a particular close can name. Only the three loops have a variable address. -/
def AddressAt : WordClose → BitVec 64 → Prop
  | .requestLoop, a | .stopLoop, a | .overflowLoop, a => ∃ n < 6, a.toNat = 0x451080 + 4*n
  | .stopFile, a | .weightsFile, a => a = 0x5510dc
  | .inputWrite, a => a = 0x451084
  | .inputRead, a => a = 0x451080
  | .outputWrite, a => a = 0x45108c
  | .markerWrite, a => a = 0x451094

theorem AddressAt.slot {c : WordClose} {a} (addr : c.AddressAt a) : SlotAddress a := by
  cases c with
  | requestLoop | stopLoop | overflowLoop => exact .inr addr
  | stopFile | weightsFile => exact .inl addr
  | inputWrite => exact .inr ⟨1,by decide,congrArg BitVec.toNat addr⟩
  | inputRead => exact .inr ⟨0,by decide,congrArg BitVec.toNat addr⟩
  | outputWrite => exact .inr ⟨3,by decide,congrArg BitVec.toNat addr⟩
  | markerWrite => exact .inr ⟨5,by decide,congrArg BitVec.toNat addr⟩

theorem load_effect (c : WordClose) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (pc : s.RIP.toNat = c.load)
    (step : Engine.step P s (.run i) = .next u es) :
    c.AddressAt (c.address s) ∧ u.regValue .rdi = (memLoad s.external (c.address s) 32).signExtend 64 := by
  cases c with
  | requestLoop =>
    have ip : s.RIP = 0x400484 := BitVec.eq_of_toNat_eq pc
    obtain ⟨n,lt,atWord⟩ := LibStores.pipe_loop_at_src inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rax + 0) 32).signExtend 64 :=
      (F400400.row400484.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨⟨n,lt,atWord⟩,by simpa [address] using reg⟩
  | stopLoop =>
    have ip : s.RIP = 0x400696 := BitVec.eq_of_toNat_eq pc
    obtain ⟨n,lt,atWord⟩ := LibStores.pipe_loop_at_src inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rax + 0) 32).signExtend 64 :=
      (F4005f0.row400696.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨⟨n,lt,atWord⟩,by simpa [address] using reg⟩
  | stopFile =>
    have ip : s.RIP = 0x4006e1 := BitVec.eq_of_toNat_eq pc
    exact ⟨rfl,(F4005f0.row4006e1.step inv.endpoint.refined.machine sel ip step).1.writes⟩
  | weightsFile =>
    have ip : s.RIP = 0x403297 := BitVec.eq_of_toNat_eq pc
    have base := Sub.Kept.Session.Src.rbxAt inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x10309c) 32).signExtend 64 :=
      (F4011a0P08.row403297.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨by simp only [AddressAt,address,base]; decide,reg⟩
  | inputWrite =>
    have ip : s.RIP = 0x4033ef := BitVec.eq_of_toNat_eq pc
    have base := Sub.Kept.Session.Src.rbxAt inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x3044) 32).signExtend 64 :=
      (F4011a0P08.row4033ef.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨by simp only [AddressAt,address,base]; decide,reg⟩
  | inputRead =>
    have ip : s.RIP = 0x4037c3 := BitVec.eq_of_toNat_eq pc
    have base := Sub.Kept.Session.Src.rbxAt inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x3040) 32).signExtend 64 :=
      (F4011a0P09.row4037c3.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨by simp only [AddressAt,address,base]; decide,reg⟩
  | outputWrite =>
    have ip : s.RIP = 0x4037e7 := BitVec.eq_of_toNat_eq pc
    have base := Sub.Kept.Session.Src.rbxAt inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x304c) 32).signExtend 64 :=
      (F4011a0P09.row4037e7.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨by simp only [AddressAt,address,base]; decide,reg⟩
  | markerWrite =>
    have ip : s.RIP = 0x40380b := BitVec.eq_of_toNat_eq pc
    have base := Sub.Kept.Session.Src.rbxAt inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rbx + 0x3054) 32).signExtend 64 :=
      (F4011a0P09.row40380b.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨by simp only [AddressAt,address,base]; decide,reg⟩
  | overflowLoop =>
    have ip : s.RIP = 0x403a17 := BitVec.eq_of_toNat_eq pc
    obtain ⟨n,lt,atWord⟩ := LibStores.pipe_loop_at_src inv src sel (by rw [ip]; decide)
    have reg : u.regValue .rdi = (memLoad s.external (s.regValue .rax + 0) 32).signExtend 64 :=
      (F4011a0P10.row403a17.step inv.endpoint.refined.machine sel ip step).1.writes
    exact ⟨⟨n,lt,atWord⟩,by simpa [address] using reg⟩

/-- A pending close reads the dword that its caller loaded, even after the
clear at that caller has replaced that dword with -1. -/
theorem at_issue_address (c : WordClose) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232)
    (chain : [c.caller] <+: callSites h) :
    ∃ pre e tail v a, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP.toNat = c.load ∧
      c.AddressAt a ∧ ctx.get .rdi = (memLoad e.before.external a 32).signExtend 64 ∧
      pid1FdLedger h = pid1FdLedger pre := by
  have live : ∃ p ∈ c.row.live, onSpan h ctx p := ⟨_,List.mem_cons_self,
    by change 0x400220 ≤ ctx.RIP.toNat; omega,Nat.le_of_eq pc,chain⟩
  obtain ⟨pre,e,tail,v,_,cut,prior,old,on,run,⟨p,hit,lo,hi,_⟩,regs,same,_⟩ :=
    ledgerRow_anchor (closed c) (by cases c <;> decide +kernel) ⟨rfl,rfl,rfl,rfl⟩ inv src here live
  obtain rfl : p = Span.at c.load := List.mem_singleton.mp hit
  have ip : e.before.RIP.toNat = c.load := Nat.le_antisymm hi lo
  obtain ⟨word,reg⟩ := load_effect c prior old on ip run
  exact ⟨pre,e,tail,v,c.address e.before,cut,prior,old,on,ip,word,(regs .rdi (List.mem_cons_self)).trans reg,same⟩

/-- A pending close reads the dword that its caller loaded, even after the
clear at that caller has replaced that dword with -1. -/
theorem at_issue (c : WordClose) {h s w ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400232)
    (chain : [c.caller] <+: callSites h) :
    ∃ pre e tail v a, h = pre ++ e :: tail ∧ Invariant installed pre e.before v ∧
      SourceFacts pre e.before ∧ Control.selected e.before ∧ e.before.RIP.toNat = c.load ∧
      SlotAddress a ∧ ctx.get .rdi = (memLoad e.before.external a 32).signExtend 64 ∧
      pid1FdLedger h = pid1FdLedger pre := by
  obtain ⟨pre,e,tail,v,a,cut,before,old,on,ip,addr,reg,same⟩ :=
    c.at_issue_address inv src here pc chain
  exact ⟨pre,e,tail,v,a,cut,before,old,on,ip,addr.slot,reg,same⟩

end WordClose
end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
