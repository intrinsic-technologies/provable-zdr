import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame
import ProvableZdr.Gate.Proof.Sub.SealSite.SealWindow
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMachine
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Contracts.CallSetup.ReadySession
import ProvableZdr.Gate.Contracts.CallSetup.ForwardField
import ProvableZdr.Gate.Proof.Crypto.LateCallProofs
import ProvableZdr.Gate.Proof.Sub.Kept.SessionRbx
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkBytes
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P00
import ProvableZdr.Gate.Census.Rows.F4011a0P00
import ProvableZdr.Gate.Proof.Wire

/-! # The READY frame at the return of the READY AES call

At the READY AES call `0x401319` (`gate_phase`'s READY arm under `record_phase`) the session sends
`f = sealReady k` for the keys `k` in the key slots (`ReadyCallSending`, a premise from the
WEIGHTS/READY arm). The READY arm has stored, in the twelve instructions of the call block
`0x4012c5 .. 0x401312` (`CallSetup.callBlocks[1]`, the block `ready_seal_pointers` reads), the
wire header `ZG1 0x85 00000015` at `0x5510e1` and the plaintext `READY` at `0x5510e9`
(`ready_head_at_call`, a forward field over the protected block, as `ReadySession`'s
`ready_before_args`). The call seals `READY` in place with the reply key, the READY nonce and the
READY AAD; its writes miss the header. So at the first return the 29 bytes at `0x5510e1` are
`f.encode` (`ready_frame_at_return`, the READY copy of `Sub.SealSite.frame_at_return`).

`ready_origin_window` is the READY copy of `Sub.SealSite.seal_origin_window`: from PID 1's step
back to `0x40131e` it recovers the CALL, its first return and the window between them. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs
open CallSetup Census WriteCensus CryptoBridge

local instance readyFrameBindings : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings 0

/-! ## The premise -/

/-- Supplied by the WEIGHTS/READY arm. At the READY AES call the session sends `sealReady k` for keys
`k` in the key slots (the last WEIGHTS write's close reply enters `.sending (sealReady k) _`,
`FileAt.close_phase`, and no PID-1 call completes up to the call). -/
def ReadyCallSending : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401319 →
    ∃ k f nx, (monAt installed h).session.phase = .sending f nx ∧ sealReady k = some f ∧ keysAt s k

/-! ## The header and the plaintext at the call -/

/-- The wire header of a READY frame: magic, kind 0x85, body length 21. -/
def readyHead : ByteArray := "ZG1".toUTF8.push 0x85 ++ Hpke.be 4 21

/-- The READY plaintext. -/
def readyPlain : ByteArray := "READY".toUTF8

theorem readyHead_list : readyHead.data.toList = [0x5a, 0x47, 0x31, 0x85, 0, 0, 0, 0x15] := by
  decide +kernel

theorem readyPlain_list : readyPlain.data.toList = [0x52, 0x45, 0x41, 0x44, 0x59] := by
  decide +kernel

theorem readyHead_size : readyHead.size = 8 := by
  change readyHead.data.size = 8
  rw [← Array.length_toList, readyHead_list]
  rfl

theorem readyPlain_size : readyPlain.size = 5 := by
  change readyPlain.data.size = 5
  rw [← Array.length_toList, readyPlain_list]
  rfl

/-- A byte string from its bytes in a selected state. -/
theorem bytesAt_of_list {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    {addr : Nat} {b : ByteArray} {l : List UInt8} (hl : b.data.toList = l)
    (seen : ∀ i, i < l.length → Control.gateByte s (addr + i) = l[i]?) :
    bytesAt s addr b := by
  subst hl
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, _, _, vm, _⟩ := m.images.source
  apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
  intro i
  rw [seen i.val i.isLt]
  exact List.getElem?_eq_getElem i.isLt

/-- A store of `width` bytes at `base` writes no address outside `[base, base + width)`. (a copy of
`Sub.SealSite.Header`'s private `misses`.) -/
private theorem misses {base : BitVec 64} {lo width a : Nat} (place : base.toNat = lo)
    (fits : lo + width ≤ 2^64) (apart : a < lo ∨ lo + width ≤ a) :
    ¬ ∃ n < width, a = (base + BitVec.ofNat 64 n).toNat := by
  rintro ⟨n, hn, rfl⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), place,
    Nat.mod_eq_of_lt (by omega)] at apart
  omega

/-- An instruction whose census row writes no memory keeps every PID-1 byte. -/
private theorem unwritten {pc : BitVec 64} (spec : WriteSpec pc .none) {h s w i u es}
    (inv : Invariant installed h s w) (on : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a :=
  (spec inv on ip run).1 a (fun write => write)

/-- The bytes of a store, read back in the target of the selected PID-1 step. -/
private theorem stored_at {h : List Edge} {s u : KernelState} (m : Control.MachineControl h s)
    (active : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing})
    {a n : Nat} {w : BitVec n} (word : memLoad u.external (BitVec.ofNat 64 a) n = w)
    (lo : 0x408000 ≤ a) (hi : a + n / 8 ≤ 0x554728) :
    ∀ j < n / 8, Control.gateByte u (a + j) = some (storedByte w j) := by
  intro j hj
  have small : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have b := stored_byte m active keep word hj (by rw [small]; omega) (by rw [small]; omega)
  rwa [small] at b

private noncomputable def readyBlock : BlockSpan := callBlocks[1]'(by decide +kernel)

/-- What the READY call block has stored before its `j`-th instruction. -/
structure HeadCarried (j : Nat) (t : KernelState) : Prop where
  magic : 1 ≤ j → ∀ k < 4,
    Control.gateByte t (0x5510e1 + k) = some (storedByte (0x8531475a : BitVec 32) k)
  word : j = 2 → t.regValue .rax = 0x4441455215000000
  second : 3 ≤ j → ∀ k < 8,
    Control.gateByte t (0x5510e5 + k) = some (storedByte (0x4441455215000000 : BitVec 64) k)
  last : 5 ≤ j → Control.gateByte t 0x5510ed = some 0x59

/-- A step from position 3 on (not the byte store at 4) that keeps the thirteen bytes. -/
private theorem head_keep {j : Nat} {t u : KernelState} (tables : KernelTables t u)
    (bytes : ∀ a, 0x5510e1 ≤ a → a < 0x5510ee → Control.gateByte u a = Control.gateByte t a)
    (f : HeadCarried j t) (pos : 3 ≤ j ∧ j ≠ 4) : KernelTables t u ∧ HeadCarried (j+1) u :=
  ⟨tables, ⟨fun _ k hk => (bytes _ (by omega) (by omega)).trans (f.magic (by omega) k hk),
    fun eq => by omega,
    fun _ k hk => (bytes _ (by omega) (by omega)).trans (f.second (by omega) k hk),
    fun _ => (bytes _ (by omega) (by omega)).trans (f.last (by omega))⟩⟩

/-- The session base at the READY arm's stores (`rbxRow`'s span `0x4012ad .. 0x4012e7`). -/
private theorem ready_rbx {h s w} (inv : Invariant installed h s w) (on : Control.selected s)
    (lo : 0x4012ad ≤ s.RIP.toNat) (hi : s.RIP.toNat ≤ 0x4012e7) : s.regValue .rbx = 0x44e040 :=
  Sub.Kept.Session.rbx_session inv on (lo := 0x4012ad) (hi := 0x4012e7) (by decide +kernel) lo hi

set_option maxRecDepth 16384 in
/-- The carried bytes at every later position of the READY call block. -/
theorem head_carried (coverage : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    {k : Nat} (past : 0 < k) (bound : k ≤ readyBlock.steps) (atPC : parentAt s (readyBlock.pc k)) :
    HeadCarried k s := by
  have member : readyBlock ∈ callBlocks := List.getElem_mem ..
  refine (field_of_block_steps member coverage 0 HeadCarried (by decide +kernel) ?_ ?_ inv past bound
    atPC).2
  · intro j t u view f
    exact ⟨fun lo k hk => (Receive.byte_view view _).trans (f.magic lo k hk),
      fun eq => (Receive.register_view view _).trans (f.word eq),
      fun lo k hk => (Receive.byte_view view _).trans (f.second lo k hk),
      fun lo => (Receive.byte_view view _).trans (f.last lo)⟩
  intro j _ h t w i u es prior on ip prev run
  have m := prior.endpoint.refined.machine
  have n : j.val < 12 := Nat.lt_of_lt_of_eq j.isLt (by decide +kernel)
  have positions : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
      j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 := by omega
  rcases positions with p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rw [p] at ip prev ⊢
  · -- 0x4012c5: magic and kind
    have ip0 : t.RIP = 0x4012c5 := ip.trans (by decide +kernel)
    have rbx := ready_rbx prior on (by rw [ip0]; decide) (by rw [ip0]; decide)
    obtain ⟨eff, ext⟩ := F4011a0P00.row4012c5.step m on ip0 run
    have stored : memLoad u.external (t.regValue .rbx + (0x1030a1 : BitVec 32).signExtend 64) 32 =
        0x8531475a := eff.writes
    have place : t.regValue .rbx + (0x1030a1 : BitVec 32).signExtend 64 = 0x5510e1 := by
      rw [rbx]; decide
    rw [place] at stored
    have keep : u.external = {t.external with backing := u.external.backing} := by rw [ext]
    exact ⟨kernelTables_of_effect eff,
      ⟨fun _ k hk => stored_at (a := 0x5510e1) m on keep stored (by decide) (by decide) k hk,
        fun eq => by omega, fun lo => by omega, fun lo => by omega⟩⟩
  · -- 0x4012cf: RAX becomes the second word
    have ip1 : t.RIP = 0x4012cf := ip.trans (by decide +kernel)
    have f := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P00.row4012cf.step m on ip1 run
    have val : u.regValue .rax = 0x4441455215000000 := eff.writes
    have same := unwritten W4011a0P00.write4012cf prior on ip1 run
    exact ⟨kernelTables_of_effect eff, ⟨fun _ k hk => (same _).trans (f.magic (by omega) k hk),
      fun _ => val, fun lo => by omega, fun lo => by omega⟩⟩
  · -- 0x4012d9: body length and `READ`
    have ip2 : t.RIP = 0x4012d9 := ip.trans (by decide +kernel)
    have f := prev (by omega)
    have rbx := ready_rbx prior on (by rw [ip2]; decide) (by rw [ip2]; decide)
    obtain ⟨eff, ext⟩ := F4011a0P00.row4012d9.step m on ip2 run
    have stored : memLoad u.external (t.regValue .rbx + (0x1030a5 : BitVec 32).signExtend 64) 64 =
        t.regValue .rax := eff.writes
    have place : t.regValue .rbx + (0x1030a5 : BitVec 32).signExtend 64 = 0x5510e5 := by
      rw [rbx]; decide
    rw [place, f.word rfl] at stored
    have keep : u.external = {t.external with backing := u.external.backing} := by rw [ext]
    have frame : ∀ a, a < 0x5510e5 ∨ 0x5510e5 + 8 ≤ a → Control.gateByte u a = Control.gateByte t a := by
      intro a apart
      refine (W4011a0P00.write4012d9 prior on ip2 run).1 a (misses (lo := 0x5510e5) ?_ (by decide) apart)
      change (t.regValue .rbx + 0x1030a5).toNat = 0x5510e5
      rw [rbx]; decide
    exact ⟨kernelTables_of_effect eff,
      ⟨fun _ k hk => (frame _ (by omega)).trans (f.magic (by omega) k hk), fun eq => by omega,
        fun _ k hk => stored_at (a := 0x5510e5) m on keep stored (by decide) (by decide) k hk,
        fun lo => by omega⟩⟩
  · -- 0x4012e0
    have ip3 : t.RIP = 0x4012e0 := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row4012e0.step m on ip3 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write4012e0 prior on ip3 run a) (prev (by omega)) (by omega)
  · -- 0x4012e7: `Y`
    have ip4 : t.RIP = 0x4012e7 := ip.trans (by decide +kernel)
    have f := prev (by omega)
    have rbx := ready_rbx prior on (by rw [ip4]; decide) (by rw [ip4]; decide)
    obtain ⟨eff, ext⟩ := F4011a0P00.row4012e7.step m on ip4 run
    have stored : memLoad u.external (t.regValue .rbx + (0x1030ad : BitVec 32).signExtend 64) 8 =
        0x59 := eff.writes
    have place : t.regValue .rbx + (0x1030ad : BitVec 32).signExtend 64 = 0x5510ed := by
      rw [rbx]; decide
    rw [place] at stored
    have keep : u.external = {t.external with backing := u.external.backing} := by rw [ext]
    have frame : ∀ a, a < 0x5510ed ∨ 0x5510ed + 1 ≤ a → Control.gateByte u a = Control.gateByte t a := by
      intro a apart
      refine (W4011a0P00.write4012e7 prior on ip4 run).1 a (misses (lo := 0x5510ed) ?_ (by decide) apart)
      change (t.regValue .rbx + 0x1030ad).toNat = 0x5510ed
      rw [rbx]; decide
    have b := stored_at (a := 0x5510ed) m on keep stored (by decide) (by decide) 0 (by decide)
    have v : storedByte (0x59 : BitVec 8) 0 = 0x59 := by decide
    rw [v] at b
    exact ⟨kernelTables_of_effect eff,
      ⟨fun _ k hk => (frame _ (by omega)).trans (f.magic (by omega) k hk), fun eq => by omega,
        fun _ k hk => (frame _ (by omega)).trans (f.second (by omega) k hk), fun _ => b⟩⟩
  · -- 0x4012ee
    have ip5 : t.RIP = 0x4012ee := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row4012ee.step m on ip5 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write4012ee prior on ip5 run a) (prev (by omega)) (by omega)
  · -- 0x4012f5: the plaintext length on the phase stack
    have ip6 : t.RIP = 0x4012f5 := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row4012f5.step m on ip6 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a lo hi => (W4011a0P00.write4012f5 prior on ip6 run).1 a
        (misses (lo := 0x4479d0) (by decide) (by decide) (by omega)))
      (prev (by omega)) (by omega)
  · have ip7 : t.RIP = 0x4012fd := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row4012fd.step m on ip7 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write4012fd prior on ip7 run a) (prev (by omega)) (by omega)
  · have ip8 : t.RIP = 0x401302 := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row401302.step m on ip8 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write401302 prior on ip8 run a) (prev (by omega)) (by omega)
  · have ip9 : t.RIP = 0x401308 := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row401308.step m on ip9 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write401308 prior on ip9 run a) (prev (by omega)) (by omega)
  · have ip10 : t.RIP = 0x40130b := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row40130b.step m on ip10 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write40130b prior on ip10 run a) (prev (by omega)) (by omega)
  · have ip11 : t.RIP = 0x401312 := ip.trans (by decide +kernel)
    obtain ⟨eff, _⟩ := F4011a0P00.row401312.step m on ip11 run
    exact head_keep (kernelTables_of_effect eff)
      (fun a _ _ => unwritten W4011a0P00.write401312 prior on ip11 run a) (prev (by omega)) (by omega)

/-- At the READY AES call: the READY wire header at `0x5510e1` and the plaintext at `0x5510e9`. -/
theorem ready_head_at_call (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    bytesAt s 0x5510e1 readyHead ∧ bytesAt s 0x5510e9 readyPlain := by
  have f := head_carried coverage inv (k := 12) (by decide) (by decide +kernel)
    ⟨_, Control.activeContext sel.1 sel.2, pc.trans (by decide +kernel)⟩
  have m := inv.endpoint.refined.machine
  have mg := f.magic (by decide)
  have sc := f.second (by decide)
  have lt := f.last (by decide)
  refine ⟨bytesAt_of_list m sel readyHead_list ?_, bytesAt_of_list m sel readyPlain_list ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    · exact (mg 0 (by decide)).trans (by decide)
    · exact (mg 1 (by decide)).trans (by decide)
    · exact (mg 2 (by decide)).trans (by decide)
    · exact (mg 3 (by decide)).trans (by decide)
    · exact (sc 0 (by decide)).trans (by decide)
    · exact (sc 1 (by decide)).trans (by decide)
    · exact (sc 2 (by decide)).trans (by decide)
    · exact (sc 3 (by decide)).trans (by decide)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    · exact (sc 4 (by decide)).trans (by decide)
    · exact (sc 5 (by decide)).trans (by decide)
    · exact (sc 6 (by decide)).trans (by decide)
    · exact (sc 7 (by decide)).trans (by decide)
    · exact lt.trans (by decide)

/-! ## The READY call's literals -/

/-- The READY nonce and AAD in the gate's read-only data. -/
def readyLiterals : List (Nat × ByteArray) := [(0x407131, readyAAD), (0x407142, readyNonce)]

private def rodata : LinuxUser.Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem image_ready_literals : ∀ row ∈ readyLiterals,
    0x407000 ≤ row.1 ∧ row.1 + row.2.size ≤ 0x407318 ∧
    ∀ i : Fin row.2.size, Qemu.image.byte (0x2a000 + (row.1 - 0x407000 + i.val)) = row.2.data[i] := by
  decide +kernel

/-- (a copy of `CallSetup.call_literal` with the READY literals.) -/
theorem ready_literal {h e im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret)
    {addr : Nat} {data : ByteArray} (member : (addr,data) ∈ readyLiterals) :
    bytesAt e.after addr data := by
  obtain ⟨lo, top, value⟩ := image_ready_literals _ member
  obtain ⟨_, _, ref, _, _⟩ := call.run
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have tables := (call_push m call).tables
  have pid' : e.after.external.task? pid1 = some ref.task := by rw [tables]; exact pid
  have vm' : e.after.external.space? ref.task.space = some ref.space := by rw [tables]; exact vm
  have seg : rodata ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have immutableBytes := call_images m call ref rodata seg (by decide +kernel)
  have exactByte (i : Fin data.size) :
      ref.space.readByte? e.after.external.backing .read (addr+i.val) = some data.data[i] := by
    have hi := i.isLt
    change 0x407000 ≤ addr at lo
    change addr + data.size ≤ 0x407318 at top
    have rd := immutableBytes (addr-0x407000+i.val) (by change _ < 0x318; omega)
    change (snapshot ref.space e.after.external.backing)[BitVec.ofNat 64 (0x407000 + (addr-0x407000+i.val))]? =
      some (Qemu.image.byte (0x2a000 + (addr-0x407000+i.val))) at rd
    rw [show 0x407000 + (addr-0x407000+i.val) = addr+i.val by omega, value i] at rd
    have natEq : (BitVec.ofNat 64 (addr+i.val)).toNat = addr+i.val := Nat.mod_eq_of_lt (by omega)
    simpa only [snapshot_low _ (by rw [natEq]; omega) (Or.inr (by rw [natEq]; omega)), natEq] using rd
  have full := (Crypto.readPrefix_bytes (space := ref.space) (backing := e.after.external.backing)
    data.data.toList addr).2
    (fun i => by
      have hi : i.val < data.size := by change i.val < data.data.size; simpa only [Array.length_toList] using i.isLt
      refine ⟨decide_eq_true (show addr+i.val < 2^47-4096 by change addr+data.size ≤ 0x407318 at top; omega), ?_⟩
      change ref.space.readByte? e.after.external.backing .read (addr+i.val) = some data.data.toList[i.val]
      rw [Array.getElem_toList]
      exact exactByte ⟨i.val,hi⟩)
  change (ref.space.readPrefix e.after.external.backing .read addr data.data.toList.length).bytes = _ at full
  rw [Array.length_toList] at full
  change memory e.after pid1 addr data.data.size = some data
  simp only [memory, pid', bind, Option.bind, vm', full, Array.length_toList, BEq.rfl]
  simp [guard, octets]

/-! ## The READY call and its first return -/

/-- The READY AES CALL and its exact intervening edges before the first hardware return (the READY
form of `Contracts.Reply.ReturnedSeal`). -/
structure ReturnedReady (call : Edge) (body : List Edge) (result : KernelState)
    (args : Crypto.GcmInput) : Prop where
  caller : call.before.RIP.toNat = ReleasePC.readyAES
  issued : CryptoCall .aesGcm call 0x40131e
  entry : call.after.RIP.toNat = Crypto.sealOp.entry
  slot : reg call.after .rsp = 0x4479c8
  observed : Crypto.sealOp.observed call.after args
  first : ∀ e ∈ body, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = 0x40131e ∧
    reg e.before .rsp = reg call.before .rsp)
  returned : ParentUser result ∧ result.RIP.toNat = 0x40131e ∧ reg result .rsp = reg call.before .rsp

/-- The post-state of each edge is the pre-state of the next one. (a copy of `SealOrigin`'s private
`before_each`.) -/
private theorem before_each {P : KernelState → Prop} {s xs t}
    (path : CryptoBridge.Edges pid1 (fun _ _ _ => True) s xs t)
    (start : P s) (after : ∀ z ∈ xs, P z.after) : ∀ z ∈ xs, P z.before := by
  induction path with
  | nil => simp
  | cons _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · exact start
    · exact ih (after _ List.mem_cons_self) (fun e mem => after e (List.mem_cons_of_mem _ mem)) z tail

/-- From PID 1's step back to `0x40131e` inside a live crypto call: the READY CALL, its first
return and the window of the call. (The READY copy of `Sub.SealSite.seal_origin_window`.) -/
theorem ready_origin_window {h s w i u es}
    (inv : Invariant installed h s w) (external : Control.LiveCrypto h s)
    (selected : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es)
    (pc : u.RIP.toNat = 0x40131e)
    (seals : Crypto.AtCall Crypto.sealOp) :
    ∃ pre call inside args, h = pre ++ call :: inside ∧
      ReturnedReady call (inside ++ [⟨s,.run i,u,es⟩]) u args ∧
      ∀ x ∈ inside, Sub.SealSite.InWindow x.before := by
  obtain ⟨pre,call,xs,im,ret,split,issued,c,edges,inside,r,n,path,live⟩ := external
  have form := c.cert.covered live selected
  have done : CryptoBridge.Done pid1 c.boundary c.watch c.final u := by
    cases path with
    | next first rest =>
      obtain ⟨z,ordinary,next⟩ := c.cert.advance live selected form first i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      have current := ((c.ownFrame live ordinary).tables.project KernelData.current (fun _ _ => rfl)).trans selected
      have here := (c.active next current).1.rip
      obtain ⟨bytes,site,_⟩ := c.formBytes (c.cert.covered next current)
      have ranges : im.text.base + im.text.lengths.size ≤ 0x400000 ∨ 0x408000 ≤ im.text.base := by
        cases im <;> decide +kernel
      obtain ⟨off,bound,location,_,_⟩ := site
      rw [here] at location
      change u.RIP.toNat = im.text.base + off at location
      rw [pc] at location
      omega
    | last lastStep =>
      obtain ⟨z,ordinary,done⟩ := c.cert.finish live selected form lastStep i
      obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
      exact done
  obtain ⟨ref,_⟩ := done.user
  have user : ParentUser u := ⟨ref.selected,by rw [← Option.some_get ref.present]; exact ref.user⟩
  have retPC : ret = 0x40131e := c.returnPC.symm.trans ((congrArg BitVec.toNat done.pc).symm.trans pc)
  subst ret
  have sites : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 = 0x40131e →
      row.1 = ReleasePC.readyAES ∧ row.2.1 = 0x30001380 := by decide +kernel
  obtain ⟨caller,callee⟩ := sites _ issued.call rfl
  have callAES : CryptoCall .aesGcm call 0x40131e := ⟨issued.run,issued.events,issued.call,
    ⟨.sealGcm,rfl,callee⟩,issued.saved,issued.stack⟩
  obtain ⟨old,atCall⟩ := inv.prefix pre.length call (by simp [split])
  rw [split, show (pre ++ call :: xs).take pre.length = pre by simp] at atCall
  -- the window
  have window : ∀ x ∈ xs, Sub.SealSite.InWindow x.before := by
    intro x mem
    obtain ⟨suf, rest, eq⟩ := List.append_of_mem mem
    rw [eq] at edges
    obtain ⟨solo0, ready0, event0⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.cryptoCall_after_state) atCall issued
    have notRet1 : ∀ edge ∈ suf, edge.after.external.current = some pid1 →
        ¬ (edge.after.RIP = c.boundary.rip ∧ edge.after.regValue .rsp = c.boundary.rsp) :=
      fun edge m => inside edge (by rw [eq]; exact List.mem_append_left _ m)
    obtain ⟨solo, _, _, _, r', m', _, live'⟩ :=
      (privconst% ProvableZdr.Gate.Census.LiveCryptoDF
        ProvableZdr.Gate.Proof.Census.LiveCryptoDF.liveCrypto_suffix_state)
        c c.path c.entry solo0 ready0 event0 (Sub.SealSite.edges_upto suf edges) notRet1
    refine ⟨solo, ?_⟩
    obtain ⟨bytes, hsite, _⟩ := c.formBytes (c.cert.covered live' solo.current)
    have hrip : r'.RIP = x.before.RIP := (c.active live' solo.current).1.rip
    rw [← hrip]
    exact Census.LiveCryptoDF.crypto_site_not_reached im hsite
  have addr : call.before.RIP = 0x401319 := BitVec.toNat_inj.mp caller
  have slot : reg call.after .rsp = 0x4479c8 := by
    have st := (CallSetup.call_stack atCall.endpoint.refined.machine callAES).2
    rw [ite_eq_right (by rw [addr]; decide)] at st
    omega
  change call.before.RIP.toNat = ReleasePC.readyAES at caller
  have site : call.before.RIP.toNat ∈ Crypto.sealOp.sites := by rw [caller]; decide
  have args := (seals.1 atCall.reached atCall site callAES callee).2.1
  obtain ⟨a,seen⟩ := args
  let avoids (k : KernelState) := k.external.current = some pid1 →
    ¬ (k.RIP = c.boundary.rip ∧ k.regValue .rsp = c.boundary.rsp)
  have preStates := before_each (P := avoids) edges (c.inside c.entry) inside
  have off {k} (skip : avoids k) :
      ¬ (ParentUser k ∧ k.RIP.toNat = 0x40131e ∧ reg k .rsp = reg call.before .rsp) := by
    rintro ⟨active,ip,sp⟩
    exact skip active.1 ⟨BitVec.toNat_inj.mp (ip.trans c.returnPC.symm),
      (BitVec.toNat_inj.mp sp).trans c.returnSP.symm⟩
  refine ⟨pre,call,xs,a,split,⟨caller,callAES,callee,slot,seen,?_,user,pc,?_⟩,window⟩
  · intro z hz
    rcases List.mem_append.mp hz with prior | last
    · exact off (preStates z prior)
    · obtain rfl := List.mem_singleton.mp last
      exact off (c.inside live)
  · exact congrArg BitVec.toNat (done.sp.trans c.returnSP)

/-! ## The frame at the return -/

/-- A READY frame's encoding is the READY header followed by the ciphertext and tag. -/
theorem ready_encode {k : Keys} {f : Frame} (sealed : sealReady k = some f) :
    ∃ ct, Hpke.gcmSeal k.rep readyNonce readyAAD readyPlain = some ct ∧ ct.size = 21 ∧
      f.encode = readyHead ++ ct := by
  change (Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8).bind
    (fun ct => some ⟨0x85,ct⟩) = some f at sealed
  obtain ⟨ct, status, eq⟩ := Option.bind_eq_some_iff.mp sealed
  obtain rfl := Option.some.inj eq
  have size : ct.size = 21 := gcmSeal_size status |>.trans (by decide)
  refine ⟨ct, status, size, ?_⟩
  unfold Frame.encode readyHead
  simp only [size]

private theorem edges_end {tid A k xs v v'} (p : CryptoBridge.Edges tid A k xs v)
    (q : CryptoBridge.Edges tid A k xs v') : v = v' := by
  induction p with
  | nil => cases q; rfl
  | cons _ _ _ ih => cases q with | cons _ _ rest => exact ih rest

private theorem edges_split {tid A k y v z} {ys : List Edge} :
    ∀ {xs : List Edge}, CryptoBridge.Edges tid A k (xs ++ y :: ys) v →
      CryptoBridge.Edges tid A k xs z → y.before = z
  | [], p, q => by cases q; cases p; rfl
  | _ :: _, p, q => by
    cases p with
    | cons _ _ restP => cases q with | cons _ _ restQ => exact edges_split restP restQ

/-- At the first return of the READY AES call: the session's frame at the call, encoded, is the
29 bytes at `0x5510e1`. (The READY copy of `Sub.SealSite.frame_at_return`.) -/
theorem ready_frame_at_return (coverage : GateTransferCoverage) (seals : Crypto.AtCall Crypto.sealOp)
    (ready : ReadyCallSending)
    {pre call body u w args} (inv : Invariant installed (pre ++ call :: body) u w)
    (found : ReturnedReady call body u args) :
    ∃ f nx, (monAt installed pre).session.phase = .sending f nx ∧ bytesAt u 0x5510e1 f.encode ∧
      f.encode.size = 0x1d := by
  obtain ⟨old, atCall⟩ := inv.prefix pre.length call (by simp)
  rw [show (pre ++ call :: body).take pre.length = pre by simp] at atCall
  have sel : Control.selected call.before := CallSetup.active found.issued
  have pc : call.before.RIP = 0x401319 := BitVec.toNat_inj.mp found.caller
  obtain ⟨k, f, nx, phase, sealed, keys⟩ := ready atCall sel pc
  obtain ⟨-, repSize, -, repAt⟩ := keys
  obtain ⟨rdi, r8⟩ := CallSetup.ready_seal_pointers coverage Crypto.LateCalls.readySession atCall sel pc
  obtain ⟨rsi, rdx, rcx, r9⟩ := CallSetup.ready_call_constants coverage atCall sel pc
  obtain ⟨head, plain⟩ := ready_head_at_call coverage atCall sel pc
  obtain ⟨ct, gcm, size, encoded⟩ := ready_encode sealed
  have m0 := atCall.endpoint.refined.machine
  have push := CallSetup.call_push m0 found.issued
  have sp : reg call.before .rsp = 0x4479d0 := by
    have st := (CallSetup.call_stack m0 found.issued).1
    rw [ite_eq_right (by rw [pc]; decide)] at st
    exact st
  have spA : reg call.after .rsp = 0x4479c8 := found.slot
  have r8A : reg call.after .r8 = 0x5510e9 := (push.registers .r8 (by decide)).trans r8
  have gcmArgs : GcmArgs call.after k.rep readyNonce readyAAD readyPlain := by
    refine ⟨repSize, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [push.registers .rdi (by decide), rdi]
      exact CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
        (by rw [repSize]; decide) repAt
    · rw [push.registers .rsi (by decide), rsi]
      exact ready_literal m0 found.issued (by simp [readyLiterals])
    · rw [push.registers .rdx (by decide), rdx]
      exact ready_literal m0 found.issued (by simp [readyLiterals])
    · rw [push.registers .rcx (by decide), rcx]
      decide
    · rw [r8A]
      exact CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
        (by rw [readyPlain_size]; decide) plain
    · rw [push.registers .r9 (by decide), r9, readyPlain_size]
  obtain ⟨keyEq, ivEq, aadEq, dataEq⟩ := Contracts.Reply.seal_arguments found.observed gcmArgs
  obtain ⟨bs, sealedBs, -, out⟩ := Crypto.AtCall.resultOfHistory .sealGcm seals inv
    (by rw [found.caller]; decide) found.issued found.entry found.first found.returned
    Crypto.aesGcmCertificate args found.observed
  rw [keyEq, ivEq, aadEq, dataEq] at sealedBs
  obtain rfl : bs = ct := Option.some.inj (sealedBs.symm.trans gcm)
  rw [r8A] at out
  -- The header survives the call: the push misses it, and so does every AES write.
  have header1 : bytesAt call.after 0x5510e1 readyHead :=
    CallSetup.call_preserves_buffer m0 found.issued (by rw [sp]; decide)
      (by rw [readyHead_size]; decide) head
  obtain ⟨c⟩ := Crypto.AtCall.invocation .sealGcm seals atCall.reached atCall
    (by rw [found.caller]; decide) found.issued found.entry Crypto.aesGcmCertificate
  have trace := (CallSetup.last_segment inv.reached).2
  have apart : ∀ j < 8, ¬ c.wrapper.writeFootprint (CryptoImage.aesGcm.output call.after)
      (reg call.after .rsp) (reg call.before .rsp) (0x5510e1 + j) := by
    intro j hj
    have lo : (CryptoImage.aesGcm.output call.after).1 = 0x5510e9 := r8A
    rw [sp, spA]
    generalize CryptoImage.aesGcm.output call.after = o at lo
    obtain ⟨o1, o2⟩ := o
    cases c.wrapper <;>
      simp only [CryptoBridge.Wrapper.writeFootprint, CryptoBridge.Wrapper.mayWrite,
        CryptoBridge.inRange, CryptoBridge.Wrapper.arena, CryptoBridge.Wrapper.stackBudget] at lo ⊢ <;>
      omega
  have kept : memory u pid1 0x5510e1 8 = memory call.after pid1 0x5510e1 8 := by
    rcases c.caller_memory_until_return (Refined.soloAtCryptoCall atCall found.issued) trace
        0x5510e1 8 (by decide) apart with ⟨keep, -⟩ | ⟨front, rest, z, split, part, done, keep⟩
    · exact keep.2
    · have atZ : z = u := by
        cases rest with
        | nil =>
          rw [List.append_nil] at split
          subst split
          exact edges_end part trace
        | cons x xs =>
          rw [split] at trace found
          have before := edges_split trace part
          obtain ⟨ref, -⟩ := done.user
          have user : ParentUser z :=
            ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩
          exact (found.first x (by simp) ⟨before ▸ user,
            before ▸ ((congrArg BitVec.toNat done.pc).trans c.returnPC),
            before ▸ congrArg BitVec.toNat (done.sp.trans c.returnSP)⟩).elim
      subst atZ
      exact keep.2
  have headerU : bytesAt u 0x5510e1 readyHead := by
    unfold bytesAt at header1 ⊢
    rw [readyHead_size] at header1 ⊢
    rw [kept]
    exact header1
  refine ⟨f, nx, phase, ?_, ?_⟩
  · rw [encoded]
    refine Receive.bytesAt_append headerU ?_
    rw [readyHead_size]
    exact out
  · rw [encoded, ByteArray.size_append, readyHead_size, size]

end ProvableZdr.Gate.Proof.Pid1Entries
