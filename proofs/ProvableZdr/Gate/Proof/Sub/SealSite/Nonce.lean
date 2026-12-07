import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F406580
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Proof.Crypto.Word
import ProvableZdr.Gate.Proof.SealTraceIncoming
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W406580

/-! The nonce PID 1 passes to AES at the REP wrapper's call.

The walk of `Registers.lean`, three instructions longer: from the load of the stored reply counter
at 0x403aa0 to the wrapper's AES call at 0x40659f. It carries the counter bytes at 0x5510d0, which
no instruction of the path writes, and the twelve nonce bytes at `phaseSP + 0x1e0` from the two
stores at 0x403ab8 and 0x403ac3. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Census.Prov CryptoBridge WriteCensus

/-- 0x403aa0 … 0x403af3 in `gate_phase`, then the wrapper 0x406580 … 0x40659f. -/
def noncePath : InstructionPath :=
  ⟨fun j => ([0x403aa0,0x403aa7,0x403aaa,0x403ab1,0x403ab8,0x403ac3,0x403acb,0x403ad3,0x403adb,
    0x403ae0,0x403ae6,0x403ae9,0x403aec,0x403af3,0x406580,0x406584,0x406587,0x40658c,0x406590,
    0x406593,0x406595,0x406599,0x40659c,0x40659f] : List (BitVec 64)).getD j 0, 23⟩

/-- The instruction before each path position in address order; the wrapper's entry follows the
call at 0x406579. -/
private def before (j : Fin 23) : Nat :=
  if j.val = 13 then 0x406579 else (noncePath.pc j.val).toNat

set_option maxRecDepth 16384 in
private theorem nonceRows : SealTraceRows noncePath before := by unfold SealTraceRows; decide +kernel

private theorem noncePath_fall (j : Fin noncePath.steps) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (prev : s.RIP.toNat = before j) (step : Engine.step P s (.run i) = .next u es)
    (reached : parentAt u (noncePath.pc (j.val+1))) : s.RIP = noncePath.pc j.val := by
  by_cases entry : j.val = 13
  · have wrong : s.RIP = 0x406579 := BitVec.toNat_inj.mp (by simpa [before,entry] using prev)
    obtain ⟨_,_,active,dest,_⟩ := Receive.direct_call_exec (dest := 0x405e1f) inv.endpoint.refined.machine sel
      (by rw [wrong]; decide +kernel) (by rw [wrong]; decide +kernel) step
    obtain ⟨ctx,view,ip⟩ := reached
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans view)
    have atTarget : u.RIP = 0x406580 := ip.trans (by rw [entry]; rfl)
    rw [dest] at atTarget
    contradiction
  · exact BitVec.toNat_inj.mp (by simpa [before,entry] using prev)

theorem noncePath_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv) :
    NoExceptionalIncoming noncePath :=
  seal_trace_incoming coverage machine noncePath before nonceRows noncePath_fall

/-- The walk has no exceptional arrival in a history with classified transfers and machine
invariants at its earlier states. -/
theorem noncePath_incoming_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h noncePath :=
  seal_trace_incoming_on noncePath before nonceRows noncePath_fall transfers machine inv

/-- The stored bytes of a zero dword followed by a byte-swapped counter are the nonce. -/
private theorem nonce_encoding (n : Nat) (small : n < 2^64) :
    ((writeBytes ⟨.mem 0x447bb0, (0 : BitVec 32)⟩ ++
      writeBytes ⟨.mem 0x447bb4, bswapSpec (BitVec.ofNat 64 n)⟩).map Prod.snd) =
      (nonce 0 n).data.toList := by
  change (List.map Prod.snd (_ ++ _)) = _
  rw [List.map_append]
  simp only [nonce, ByteArray.data_append, Array.toList_append]
  rw [show (writeBytes ⟨.mem 0x447bb0, (0 : BitVec 32)⟩).map Prod.snd = (Hpke.be 4 0).data.toList by decide +kernel]
  apply congrArg (List.append ((Hpke.be 4 0).data.toList))
  simp only [writeBytes, List.map_map, Standards.SECG.ECC.Encoding.natToOctets,
      Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 8 := List.mem_range.mp mem
  change storedByte (bswapSpec (BitVec.ofNat 64 n)) i = _
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide]

/-- The twelve nonce bytes from the two stored words, for any 64-bit counter. -/
theorem nonce_from_words {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {n : Nat} (small : n < 2^64)
    (lo4 : ∀ i < 4, Control.gateByte s (0x447bb0 + i) = some (storedByte (0 : BitVec 32) i))
    (hi8 : ∀ i < 8, Control.gateByte s (0x447bb4 + i) =
      some (storedByte (bswapSpec (BitVec.ofNat 64 n)) i)) :
    bytesAt s 0x447bb0 (nonce 0 n) := by
  let wordBytes {k : Nat} (x : BitVec k) := octets ((List.range (k / 8)).map (storedByte x))
  obtain ⟨ref, _, sid⟩ := m.user active
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have h1 : bytesAt s 0x447bb0 (wordBytes (0 : BitVec 32)) := by
    apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 4 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x447bb0 + i.val) =
      some (((List.range 4).map (storedByte (0 : BitVec 32)))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact lo4 i.val hi
  have h2 : bytesAt s 0x447bb4 (wordBytes (bswapSpec (BitVec.ofNat 64 n))) := by
    apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 8 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x447bb4 + i.val) =
      some (((List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 n))))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact hi8 i.val hi
  have all := Receive.bytesAt_append h1 h2
  have encoded : wordBytes (0 : BitVec 32) ++ wordBytes (bswapSpec (BitVec.ofNat 64 n)) = nonce 0 n := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [← nonce_encoding n small, List.map_append]
    simp only [wordBytes, octets, ByteArray.data_append, Array.toList_append,
      writeBytes, List.map_map]
    rfl
  exact encoded ▸ all

/-- Eight little-endian bytes are the stored bytes of the word they encode. -/
private theorem counter_encoding (w : BitVec 64) :
    littleBytes 8 w.toNat = octets ((List.range 8).map (storedByte w)) := by
  let bytes := (List.range 8).map (storedByte w)
  have len : bytes.length = 8 := by simp [bytes]
  have decoded : bytes.foldr (fun b acc => acc*256+b.toNat) 0 = w.toNat := by
    let b := storedByte w
    change [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7].foldr _ _ = w.toNat
    simp only [List.foldr_cons,List.foldr_nil,b,storedByte,Nat.shiftRight_eq_div_pow,
      UInt8.toNat_ofNat',Nat.reduceMul,Nat.reducePow]
    have cap := w.isLt
    omega
  simpa only [decoded] using Crypto.littleBytes_of_fold bytes len

/-- The bytes the walk watches: the stored counter and the nonce slot. -/
private def Watched (a : Nat) : Prop :=
  (0x5510d0 ≤ a ∧ a < 0x5510d8) ∨ (0x447bb0 ≤ a ∧ a < 0x447bbc)

/-- A store of `width` bytes at `base` writes no address outside `[base, base + width)`. -/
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

/-- The stack pointer anywhere in `gate_phase`. -/
private theorem phase_rsp {h s} (m : Control.MachineControl h s) (on : Control.selected s)
    (inside : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4) : s.regValue .rsp = 0x4479d0 :=
  BitVec.toNat_inj.mp (m.dispatcher.stack _ (Control.activeContext on.1 on.2) (.inl inside))

/-- The facts carried at path position `j`, for the counter word `word`. -/
private structure Carried (j : Nat) (t : KernelState) (word : BitVec 64) : Prop where
  counter : ∀ k < 8, Control.gateByte t (0x5510d0 + k) = some (storedByte word k)
  base : j ≤ 2 → t.regValue .rbx = 0x44e040
  loaded : j = 1 → t.regValue .rax = word
  swapped : 2 ≤ j → j ≤ 5 → t.regValue .rax = bswapSpec word
  low : 5 ≤ j → ∀ k < 4, Control.gateByte t (0x447bb0 + k) = some (storedByte (0 : BitVec 32) k)
  high : 6 ≤ j → ∀ k < 8, Control.gateByte t (0x447bb4 + k) = some (storedByte (bswapSpec word) k)
  entry : j = 14 → t.regValue .rsp = 0x4479c8
  stack : 15 ≤ j → j ≤ 20 → t.regValue .rsp = 0x4479b0

/-- A step that keeps the watched bytes and assigns none of the registers still in use. -/
private theorem advance {j : Nat} {d : Syntax.Reg} {s u : KernelState} {word : BitVec 64}
    (k : Kept d s u) (bytes : ∀ a, Watched a → Control.gateByte u a = Control.gateByte s a)
    (f : Carried j s word) (plain : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 13 ∧ j ≠ 14)
    (free : (j ≤ 4 → d ≠ .rax) ∧ (15 ≤ j → j ≤ 19 → d ≠ .rsp)) :
    KernelTables s u ∧ ∃ word, Carried (j+1) u word := by
  obtain ⟨rax, rsp⟩ := free
  exact ⟨k.tables, word,
    fun i hi => (bytes (0x5510d0 + i) (.inl ⟨by omega, by omega⟩)).trans (f.counter i hi),
    fun le => by omega, fun eq => by omega,
    fun lo hi => (k.regs _ (rax (by omega)).symm).trans (f.swapped (by omega) (by omega)),
    fun lo i hi => (bytes (0x447bb0 + i) (.inr ⟨by omega, by omega⟩)).trans (f.low (by omega) i hi),
    fun lo i hi => (bytes (0x447bb4 + i) (.inr ⟨by omega, by omega⟩)).trans (f.high (by omega) i hi),
    fun eq => by omega,
    fun lo hi => (k.regs _ (rsp (by omega) (by omega)).symm).trans (f.stack (by omega) (by omega))⟩

/-- Session base at the load of the reply counter. -/
def NonceSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x403aa0 →
    s.regValue .rbx = 0x44e040

set_option maxRecDepth 16384 in
/-- The carried counter and nonce bytes at every later position of the path. -/
private theorem carried_on_path (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h noncePath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403aa0 →
      s.regValue .rbx = 0x44e040)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : 0 < k)
    (bound : k ≤ 23) (atPC : parentAt s (noncePath.pc k)) : ∃ word, Carried k s word := by
  refine (historyField_of_path_steps_when (b := noncePath) Q back incoming 0
    (fun j _ t => ∃ word, Carried j t word) (by decide +kernel) ?_ ?_ qh inv past bound atPC).2
  · intro j _ e view f
    obtain ⟨word, f⟩ := f
    exact ⟨word, fun i hi => (Receive.byte_view view _).trans (f.counter i hi),
      fun le => (Receive.register_view view _).trans (f.base le),
      fun eq => (Receive.register_view view _).trans (f.loaded eq),
      fun lo hi => (Receive.register_view view _).trans (f.swapped lo hi),
      fun lo i hi => (Receive.byte_view view _).trans (f.low lo i hi),
      fun lo i hi => (Receive.byte_view view _).trans (f.high lo i hi),
      fun eq => (Receive.register_view view _).trans (f.entry eq),
      fun lo hi => (Receive.register_view view _).trans (f.stack lo hi)⟩
  intro j _ h t w i u es v q prior on ip prev run after _
  have m := prior.endpoint.refined.machine
  have n : j.val < 23 := j.isLt
  have positions : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
      j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨
      j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨
      j.val = 20 ∨ j.val = 21 ∨ j.val = 22 := by omega
  rcases positions with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rw [p] at ip prev ⊢
  · -- 0x403aa0: RAX becomes the stored counter
    obtain ⟨eff, _⟩ := F4011a0P10.row403aa0.step m on ip run
    have k := kept_of_effect (d := .rax) eff rfl
    have base := source q prior on ip
    have val : u.regValue .rax =
        memLoad t.external (t.regValue .rbx + (0x103090 : BitVec 32).signExtend 64) 64 := eff.writes
    have place : t.regValue .rbx + (0x103090 : BitVec 32).signExtend 64 = 0x5510d0 := by
      rw [base]; decide
    rw [place] at val
    have same := unwritten W4011a0P10.write403aa0 prior on ip run
    exact ⟨k.tables, memLoad t.external 0x5510d0 64,
      fun i hi => (same _).trans (Receive.stored_word_bytes m on 0x5510d0 _ rfl (by decide) (by decide) i hi),
      fun _ => (k.regs _ (by decide)).trans base, fun _ => val, fun lo => by omega,
      fun lo => by omega, fun lo => by omega, fun eq => by omega, fun lo => by omega⟩
  · -- 0x403aa7: the counter in big-endian byte order
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aa7.step m on ip run
    have k := kept_of_effect (d := .rax) eff rfl
    have val : u.regValue .rax = bswapSpec (t.regValue .rax) := eff.writes
    have same := unwritten W4011a0P10.write403aa7 prior on ip run
    exact ⟨k.tables, word, fun i hi => (same _).trans (f.counter i hi),
      fun _ => (k.regs _ (by decide)).trans (f.base (by omega)), fun eq => by omega,
      fun _ _ => by rw [val, f.loaded rfl], fun lo => by omega, fun lo => by omega,
      fun eq => by omega, fun lo => by omega⟩
  · -- 0x403aaa: the header store lands above the counter
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aaa.step m on ip run
    have base := f.base (by omega)
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by decide)
    refine (W4011a0P10.write403aaa prior on ip run).1 a (misses (lo := 0x5510e9) ?_ (by decide) ?_)
    · change (t.regValue .rbx + 0x1030a9).toNat = 0x5510e9
      rw [base]; decide
    · unfold Watched at watched; omega
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ab1.step m on ip run
    exact advance (kept_of_effect (d := .rbx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ab1 prior on ip run a) f (by omega) (by decide)
  · -- 0x403ab8: the nonce's domain word
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ab8.step m on ip run
    have k := kept_of_effect (d := .rcx) eff rfl
    have rsp := phase_rsp m on (by rw [ip]; decide)
    have stored : memLoad u.external (t.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 32 = 0 :=
      eff.writes
    have place : t.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 := by
      rw [rsp]; decide
    rw [place] at stored
    have frame : ∀ a, a < 0x447bb0 ∨ 0x447bb0 + 4 ≤ a → Control.gateByte u a = Control.gateByte t a :=
      fun a apart => (W4011a0P10.write403ab8 prior on ip run).1 a (misses (by decide) (by decide) apart)
    exact ⟨k.tables, word, fun i hi => (frame _ (by omega)).trans (f.counter i hi),
      fun le => by omega, fun eq => by omega,
      fun _ _ => (k.regs _ (by decide)).trans (f.swapped (by omega) (by omega)),
      fun _ i hi => Receive.weights_bss_word_byte after.endpoint.refined.machine
        (Receive.selected_of_tables on k.tables) 0x447bb0 (0 : BitVec 32) stored i (by omega)
        (by change 0x408000 ≤ 0x447bb0 + i; omega) (by change 0x447bb0 + i < 0x554728; omega),
      fun lo => by omega, fun eq => by omega, fun lo => by omega⟩
  · -- 0x403ac3: the nonce's counter word
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ac3.step m on ip run
    have k := kept_of_effect (d := .rcx) eff rfl
    have rsp := phase_rsp m on (by rw [ip]; decide)
    have stored : memLoad u.external (t.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64) 64 =
        t.regValue .rax := eff.writes
    have place : t.regValue .rsp + (0x1e4 : BitVec 32).signExtend 64 = 0x447bb4 := by
      rw [rsp]; decide
    rw [place, f.swapped (by omega) (by omega)] at stored
    have frame : ∀ a, a < 0x447bb4 ∨ 0x447bb4 + 8 ≤ a → Control.gateByte u a = Control.gateByte t a :=
      fun a apart => (W4011a0P10.write403ac3 prior on ip run).1 a (misses (by decide) (by decide) apart)
    exact ⟨k.tables, word, fun i hi => (frame _ (by omega)).trans (f.counter i hi),
      fun le => by omega, fun eq => by omega, fun lo hi => by omega,
      fun _ i hi => (frame _ (by omega)).trans (f.low (by omega) i hi),
      fun _ => Receive.stored_word_bytes after.endpoint.refined.machine
        (Receive.selected_of_tables on k.tables) 0x447bb4 _ stored (by decide) (by decide),
      fun eq => by omega, fun lo => by omega⟩
  · -- 0x403acb: the plaintext length goes to the top of the frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403acb.step m on ip run
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by decide)
    refine (W4011a0P10.write403acb prior on ip run).1 a (misses (lo := 0x4479d0) (by decide) (by decide) ?_)
    unfold Watched at watched; omega
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ad3.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ad3 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403adb.step m on ip run
    exact advance (kept_of_effect (d := .rcx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403adb prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae0.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae0 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae6.step m on ip run
    exact advance (kept_of_effect (d := .rdi) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae6 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae9.step m on ip run
    exact advance (kept_of_effect (d := .r8) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae9 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aec.step m on ip run
    exact advance (kept_of_effect (d := .rdx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403aec prior on ip run a) f (by omega) (by decide)
  · -- 0x403af3: the direct call pushes its return word below the frame
    obtain ⟨word, f⟩ := prev (by omega)
    have rsp := phase_rsp m on (by rw [ip]; decide)
    obtain ⟨row, _, site, _⟩ := gateCallSite_of_length (pc := t.RIP) (n := 5)
      (by rw [ip]; decide +kernel)
    obtain ⟨_, slot, _, tables, _⟩ := row.enter m on site run
    have top : u.regValue .rsp = 0x4479c8 := by
      have moved : u.regValue .rsp = t.regValue .rsp - 8 := slot
      rw [moved, rsp]; decide
    have bytes : ∀ a, Watched a → Control.gateByte u a = Control.gateByte t a := by
      intro a watched
      refine (W4011a0P10.write403af3 prior on ip run).1 a (misses (lo := 0x4479c8) ?_ (by decide) ?_)
      · change (t.regValue .rsp - 8).toNat = 0x4479c8
        rw [rsp]; decide
      · unfold Watched at watched; omega
    exact ⟨tables, word,
      fun i hi => (bytes (0x5510d0 + i) (.inl ⟨by omega, by omega⟩)).trans (f.counter i hi),
      fun le => by omega, fun eq => by omega, fun lo hi => by omega,
      fun _ i hi => (bytes (0x447bb0 + i) (.inr ⟨by omega, by omega⟩)).trans (f.low (by omega) i hi),
      fun _ i hi => (bytes (0x447bb4 + i) (.inr ⟨by omega, by omega⟩)).trans (f.high (by omega) i hi),
      fun _ => top, fun lo => by omega⟩
  · -- 0x406580: the wrapper's frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406580.step m on ip run
    have k := kept_of_effect (d := .rsp) eff rfl
    have moved : u.regValue .rsp = t.regValue .rsp - 0x18 := eff.writes
    have same := unwritten W406580.write406580 prior on ip run
    exact ⟨k.tables, word, fun i hi => (same _).trans (f.counter i hi),
      fun le => by omega, fun eq => by omega, fun lo hi => by omega,
      fun _ i hi => (same _).trans (f.low (by omega) i hi),
      fun _ i hi => (same _).trans (f.high (by omega) i hi),
      fun eq => by omega, fun _ _ => by rw [moved, f.entry rfl]; decide⟩
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406584.step m on ip run
    exact advance (kept_of_effect (d := .r10) eff rfl)
      (fun a _ => unwritten W406580.write406584 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406587.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl)
      (fun a _ => unwritten W406580.write406587 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row40658c.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W406580.write40658c prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406590.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl)
      (fun a _ => unwritten W406580.write406590 prior on ip run a) f (by omega) (by decide)
  · -- 0x406593: the capacity branch changes no register
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨_, ext, gpr, _⟩ := Receive.jumpForm_step_exact (.jcc8 7 0x1c) m on
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
    have k : Kept .rax t u := ⟨by unfold KernelTables; rw [ext], fun r _ => by
      unfold X86.State.regValue; simp only [gpr]⟩
    exact advance k (fun a _ => unwritten W406580.write406593 prior on ip run a) f (by omega) (by decide)
  · -- 0x406595: the output-length slot of the wrapper's frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406595.step m on ip run
    have rsp := f.stack (by omega) (by omega)
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by decide)
    refine (W406580.write406595 prior on ip run).1 a (misses (lo := 0x4479b0) ?_ (by decide) ?_)
    · change (t.regValue .rsp + 0x0).toNat = 0x4479b0
      rw [rsp]; decide
    · unfold Watched at watched; omega
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406599.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W406580.write406599 prior on ip run a) f (by omega) (by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row40659c.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl)
      (fun a _ => unwritten W406580.write40659c prior on ip run a) f (by omega) (by decide)

/-- At the wrapper's AES call the nonce slot holds the nonce of the reply counter. -/
theorem replySealNonce_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h noncePath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403aa0 →
      s.regValue .rbx = 0x44e040)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    bytesAt s (Control.phaseSP + 0x1e0) (nonce 0 w.next) := by
  obtain ⟨word, f⟩ := carried_on_path Q back incoming source qh inv (k := 23) (by decide) (by decide)
    ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  obtain ⟨_, _, _, _, bound, counter⟩ := inv.endpoint.memory.serving sel.1 (by simp [pc])
  have m := inv.endpoint.refined.machine
  have fromNat : (BitVec.ofNat 64 w.next).toNat = w.next := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt bound
  have encoded := counter_encoding (BitVec.ofNat 64 w.next)
  rw [fromNat] at encoded
  rw [encoded] at counter
  obtain ⟨ref, _, sid⟩ := m.user sel
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have same : word = BitVec.ofNat 64 w.next := by
    apply storedByte_injective (by decide)
    intro k hk
    have seen := Receive.observed_bytes_of_bytesAt (Option.get_mem ref.present) (sid ▸ vm) counter
      ⟨k, by simpa [octets] using hk⟩
    change Control.gateByte s (0x5510d0 + k) = some
      (((List.range 8).map (storedByte (BitVec.ofNat 64 w.next)))[k]'(by simpa using hk)) at seen
    rw [List.getElem_map, List.getElem_range] at seen
    exact Option.some.inj ((f.counter k hk).symm.trans seen)
  subst same
  exact nonce_from_words m sel bound (f.low (by decide)) (f.high (by decide))

/-- At the wrapper's AES call the nonce slot holds the nonce of the reply counter. -/
theorem replySealNonce_of_source (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) (source : NonceSource) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    bytesAt s (Control.phaseSP + 0x1e0) (nonce 0 w.next) :=
  replySealNonce_when (fun _ => True) (fun _ => trivial) (fun _ iv => noncePath_incoming coverage machine iv)
    (fun _ prior sel pc => source prior sel pc) trivial inv sel pc

/-- The session base at 0x403aa0 of one state, from its selected-table clause. -/
theorem nonceSource_of_holds {h s} (sel : Control.selected s) (pc : s.RIP = 0x403aa0)
    (table : Control.selected s → (gateTable (ThreadContext.capture s).RIP.toNat).isSome →
      HoldsAt gateTable h s (ThreadContext.capture s)) : s.regValue .rbx = 0x44e040 := by
  have row : (ThreadContext.capture s).RIP.toNat ∈ sessionBlock := by
    change s.RIP.toNat ∈ sessionBlock
    rw [pc]
    decide
  have listed : (gateTable (ThreadContext.capture s).RIP.toNat).isSome := by
    change (gateTable s.RIP.toNat).isSome
    rw [pc]
    decide +kernel
  exact sessionBase_of_table row (table sel listed)

/-- The session base is the table's `sessionBlock` row at 0x403aa0. -/
theorem nonceSource_of_table (table : SelectedTable) : NonceSource := by
  intro h s w inv sel pc
  have row : (ThreadContext.capture s).RIP.toNat ∈ sessionBlock := by
    change s.RIP.toNat ∈ sessionBlock
    rw [pc]
    decide
  have listed : (gateTable (ThreadContext.capture s).RIP.toNat).isSome := by
    change (gateTable s.RIP.toNat).isSome
    rw [pc]
    decide +kernel
  exact sessionBase_of_table row (table inv sel listed)

end ProvableZdr.Gate.Proof.Sub.SealSite
