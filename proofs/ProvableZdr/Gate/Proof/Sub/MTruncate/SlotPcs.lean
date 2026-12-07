import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Contracts.CallSetup.CallOrigins
import ProvableZdr.Gate.Contracts.CallSetup.CallRows
import ProvableZdr.Gate.Contracts.Coverage.MachineFields
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotDefs

/-! Program-position tables for the child-slot invariant, with the kernel-checked facts about
the release that the history induction consumes.

PID 1's program counter is classified as
* *dead*: no child can be live there (gate_cleanup past its two guards, open_once, the fork
  wrapper before its RET, the fork CALL, gate_main's two boot stores, the wait4 wrapper's RET);
* *tail*: the terminal `gate_stop` scrub and pause loop;
* *fork*: the parent's fork window, from the fork wrapper's RET to the slot store;
* *lane*: after one of the four slot clears, up to the wait4 SYSCALL;
* *clause*: a PC with a register or flag fact (the gate_cleanup guards, the kill CALLs, the
  instructions between a kill and its slot clear);
* *plain*: everything else. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser CallSetup Census

abbrev Reg := X86.Syntax.Reg

def deadPC (n : Nat) : Bool :=
  (0x400648 ≤ n && n < 0x400972 && n != 0x4008e5) || (0x4003d0 ≤ n && n < 0x4003e9) ||
    (0x400200 ≤ n && n < 0x400216) || n == 0x4037a5 || n == 0x400b4b || n == 0x400b56 || n == 0x400272

def tailPC (n : Nat) : Bool := n == 0x4000a7 || n == 0x4000a9 || n == 0x4000ae || n == 0x4000b0

def forkPC (n : Nat) : Bool :=
  n == 0x400216 || n == 0x4037aa || n == 0x4037ad || n == 0x4037b3 || n == 0x4037b9 || n == 0x4037bc

/-- After a slot clear, through the wait4 wrapper's SYSCALL. `Mem` is not required here. -/
def lanePCs : List Nat :=
  [0x400436, 0x40043e, 0x400443, 0x400446, 0x400633, 0x40063b, 0x400640, 0x400643,
   0x40387f, 0x40388a, 0x403892, 0x403895, 0x4039ac, 0x4039b7, 0x4039bf, 0x4039c2,
   0x400260, 0x400262, 0x400265, 0x400268, 0x40026b, 0x400270]

def lanePC (n : Nat) : Bool := lanePCs.contains n

/-- The register that holds the child at this PC. -/
def carrier (n : Nat) : Option Reg :=
  if [0x40061b, 0x40061e, 0x400620, 0x400623, 0x400628, 0x400633, 0x40063b, 0x400640,
      0x400643].contains n then some .rbx
  else if [0x40041f, 0x400422, 0x400425, 0x400429, 0x40042c, 0x40042e, 0x400436, 0x40043e,
      0x400443, 0x400446].contains n then some .r14
  else if [0x403865, 0x403868, 0x40386a, 0x40386e, 0x403874, 0x40387f, 0x40388a, 0x403892,
      0x403895].contains n then some .r13
  else if [0x4039a1, 0x4039ac, 0x4039b7, 0x4039bf, 0x4039c2].contains n then some .r15
  else none

/-- The four kill CALLs and the register their `mov rdi, _` copied. -/
def killCall (n : Nat) : Option Reg :=
  if n == 0x40041a then some .r14 else if n == 0x400623 then some .rbx
  else if n == 0x403860 then some .r13 else if n == 0x40399c then some .r15 else none

/-- RDI holds the child: the four wait4 CALLs and the wait4 wrapper up to its SYSCALL. -/
def rdiTid (n : Nat) : Bool :=
  [0x400446, 0x400643, 0x403895, 0x4039c2, 0x400260, 0x400262, 0x400265, 0x400268, 0x40026b,
   0x400270].contains n

def clausePC (n : Nat) : Bool :=
  (carrier n).isSome || (killCall n).isSome || rdiTid n || n == 0x40060e || n == 0x40061e

def special (n : Nat) : Bool :=
  (0x400000 ≤ n && n < 0x407000) && (deadPC n || tailPC n || forkPC n || lanePC n || clausePC n)

/-- The static successors that a step specification names. A REP instruction may also stay put,
and a jump table lands on a linked indirect target. -/
def stepTargets : StepKind → List (BitVec 64)
  | .ord _ (.fall n) => [n]
  | .ord _ (.branch t f) => t :: f.toList
  | .ord _ (.callDirect t) => [t]
  | .ord _ (.callIndirect t) => [t]
  | .ord _ (.rep f) => [f]
  | _ => []

/-- Entries from a plain PC into a special one. A tail entry needs nothing; the fork CALL and the
boot slot clear are dead by `empty_at_fork_call` and `BootSlotClear`; the rest set a clause. -/
def allowedEntry (p t : Nat) : Bool :=
  tailPC t || t == 0x4037a5 || t == 0x400b4b ||
    [(0x400607, 0x40060e), (0x400614, 0x40061b), (0x400417, 0x40041a), (0x40385d, 0x403860),
     (0x403999, 0x40399c)].contains (p, t)

/-- Call sites whose continuation is special: the kill CALLs, gate_cleanup's calls of
close/open_once/clock_nanosleep, the fork CALL and gate_cleanup's wait4 CALL. -/
def retSites : List Nat :=
  [0x40041a, 0x400623, 0x403860, 0x40399c, 0x4006a7, 0x4006f7, 0x4008d6, 0x4008c9, 0x400900,
   0x400951, 0x4037a5, 0x400643]

/-- A plain PC's named successors are plain or an allowed entry. -/
def egressOK (e : BitVec 64 × StepKind) : Bool :=
  special e.1.toNat || (stepTargets e.2).all (fun t => !special t.toNat || allowedEntry e.1.toNat t.toNat)

set_option maxRecDepth 100000 in
private theorem egress_SpecialRows : Census.SpecialRows.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400000 : Census.F400000.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400014 : Census.F400014.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400047 : Census.F400047.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400083 : Census.F400083.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4000c0 : Census.F4000c0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4000e0 : Census.F4000e0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400100 : Census.F400100.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400120 : Census.F400120.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400140 : Census.F400140.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400160 : Census.F400160.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400180 : Census.F400180.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4001a0 : Census.F4001a0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4001c0 : Census.F4001c0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4001e0 : Census.F4001e0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400200 : Census.F400200.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400220 : Census.F400220.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400240 : Census.F400240.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400260 : Census.F400260.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400280 : Census.F400280.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4002a0 : Census.F4002a0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4002c0 : Census.F4002c0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4002e0 : Census.F4002e0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400310 : Census.F400310.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400330 : Census.F400330.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400350 : Census.F400350.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400370 : Census.F400370.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400390 : Census.F400390.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4003b0 : Census.F4003b0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4003d0 : Census.F4003d0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4003f0 : Census.F4003f0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400400 : Census.F400400.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400510 : Census.F400510.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400560 : Census.F400560.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4005f0 : Census.F4005f0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400980P0 : Census.F400980P0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400980P1 : Census.F400980P1.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F400980P2 : Census.F400980P2.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P00 : Census.F4011a0P00.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P01 : Census.F4011a0P01.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P02 : Census.F4011a0P02.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P03 : Census.F4011a0P03.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P04 : Census.F4011a0P04.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P05 : Census.F4011a0P05.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P06 : Census.F4011a0P06.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P07 : Census.F4011a0P07.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P08 : Census.F4011a0P08.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P09 : Census.F4011a0P09.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P10 : Census.F4011a0P10.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P11 : Census.F4011a0P11.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P12 : Census.F4011a0P12.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P13 : Census.F4011a0P13.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P14 : Census.F4011a0P14.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P15 : Census.F4011a0P15.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P16 : Census.F4011a0P16.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P17 : Census.F4011a0P17.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P18 : Census.F4011a0P18.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P19 : Census.F4011a0P19.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4011a0P20 : Census.F4011a0P20.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e1f : Census.F405e1f.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e30 : Census.F405e30.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e40 : Census.F405e40.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e49 : Census.F405e49.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e60 : Census.F405e60.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F405e70 : Census.F405e70.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406010 : Census.F406010.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406060 : Census.F406060.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4062b0 : Census.F4062b0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406310 : Census.F406310.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4063b0 : Census.F4063b0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406410 : Census.F406410.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406520 : Census.F406520.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406578 : Census.F406578.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406580 : Census.F406580.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4065d0 : Census.F4065d0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4066d0 : Census.F4066d0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406720 : Census.F406720.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F4067f0 : Census.F4067f0.entries.all egressOK = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem egress_F406820 : Census.F406820.entries.all egressOK = true := by decide +kernel

private theorem egress_regions : All.allRegions.all (fun r => r.all egressOK) = true := by
  simp only [All.allRegions, List.all_cons, List.all_nil, Bool.and_true, egress_SpecialRows, egress_F400000, egress_F400014, egress_F400047, egress_F400083, egress_F4000c0, egress_F4000e0, egress_F400100, egress_F400120, egress_F400140, egress_F400160, egress_F400180, egress_F4001a0, egress_F4001c0, egress_F4001e0, egress_F400200, egress_F400220, egress_F400240, egress_F400260, egress_F400280, egress_F4002a0, egress_F4002c0, egress_F4002e0, egress_F400310, egress_F400330, egress_F400350, egress_F400370, egress_F400390, egress_F4003b0, egress_F4003d0, egress_F4003f0, egress_F400400, egress_F400510, egress_F400560, egress_F4005f0, egress_F400980P0, egress_F400980P1, egress_F400980P2, egress_F4011a0P00, egress_F4011a0P01, egress_F4011a0P02, egress_F4011a0P03, egress_F4011a0P04, egress_F4011a0P05, egress_F4011a0P06, egress_F4011a0P07, egress_F4011a0P08, egress_F4011a0P09, egress_F4011a0P10, egress_F4011a0P11, egress_F4011a0P12, egress_F4011a0P13, egress_F4011a0P14, egress_F4011a0P15, egress_F4011a0P16, egress_F4011a0P17, egress_F4011a0P18, egress_F4011a0P19, egress_F4011a0P20, egress_F405e1f, egress_F405e30, egress_F405e40, egress_F405e49, egress_F405e60, egress_F405e70, egress_F406010, egress_F406060, egress_F4062b0, egress_F406310, egress_F4063b0, egress_F406410, egress_F406520, egress_F406578, egress_F406580, egress_F4065d0, egress_F4066d0, egress_F406720, egress_F4067f0, egress_F406820]

theorem egress {p : BitVec 64} {k : StepKind} (mem : (p, k) ∈ All.allEntries)
    (plain : special p.toNat = false) {t : BitVec 64} (target : t ∈ stepTargets k)
    (hit : special t.toNat = true) : allowedEntry p.toNat t.toNat = true := by
  obtain ⟨reg, inReg, member⟩ := List.mem_flatten.mp mem
  have row := List.all_eq_true.mp (List.all_eq_true.mp egress_regions reg inReg) _ member
  simp only [egressOK, plain, Bool.false_or] at row
  have one := List.all_eq_true.mp row t target
  simpa [hit] using one

set_option maxRecDepth 100000 in
private theorem retSites_checked :
    (gateCallSites.map (fun row => (row.pc.toNat, row.form.length))).all
      (fun r => !special (r.1 + r.2) || retSites.contains r.1) = true := by
  decide +kernel

/-- A measured CALL whose continuation is special is one of `retSites`. -/
theorem ret_site {pc : BitVec 64} {n : Nat} (len : gateCallLength pc.toNat = some n)
    (hit : special (pc.toNat + n) = true) : pc.toNat ∈ retSites := by
  obtain ⟨row, member, rfl, rfl⟩ := gateCallSite_of_length len
  have one := List.all_eq_true.mp retSites_checked _ (List.mem_map_of_mem member)
  simp only [hit, Bool.not_true, Bool.false_or] at one
  exact List.contains_iff_mem.mp one

theorem indirect_plain : ∀ t ∈ indirectTargets, special t = false := by decide +kernel

theorem crypto_plain : ∀ r ∈ ReleasePC.cryptoCalls, special r.2.2 = false := by decide +kernel

/-- Special syscall continuations: the fork and wait4 wrapper RETs, open_once's RET and the pause
loop's jump. -/
theorem syscall_returns : ∀ p ∈ syscallPCs.map BitVec.toNat, special (p + 2) = true →
    p + 2 ∈ [0x400216, 0x400272, 0x4003e8, 0x4000b0] := by decide +kernel

private theorem rows57 : ∀ r ∈ Coverage.syscallRows, r.2 = 57 → r.1 = 0x400214 := by decide +kernel
private theorem rows61 : ∀ r ∈ Coverage.syscallRows, r.2 = 61 → r.1 = 0x400270 := by decide +kernel

theorem fork_row {pc : Nat} (row : (pc, 57) ∈ Coverage.syscallRows) : pc = 0x400214 :=
  rows57 _ row rfl

theorem wait_row {pc : Nat} (row : (pc, 61) ∈ Coverage.syscallRows) : pc = 0x400270 :=
  rows61 _ row rfl

theorem writers_special : ∀ w ∈ childSlotWriterPCs.map BitVec.toNat, special w = true := by
  decide +kernel

end ProvableZdr.Gate.Proof.Sub.MTruncate
