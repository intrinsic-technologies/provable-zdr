import ProvableZdr.Gate.Proof.Sub.SealSite.Nonce

/-! The wire header PID 1 has stored in front of the reply record at the REP wrapper's AES call.

The walk of `Nonce.lean`, two instructions longer at the front: from the header constant at
0x403a8f to the wrapper's AES call at 0x40659f. It carries the sixteen bytes at 0x5510e1: the
magic, kind and body length from the store at 0x403a99, and the big-endian reply counter from the
store at 0x403aaa. With the ciphertext that the call writes at 0x5510f1 they are the encoded reply
frame. -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup Census Census.Prov CryptoBridge WriteCensus

/-- 0x403a8f … 0x403af3 in `gate_phase`, then the wrapper 0x406580 … 0x40659f. -/
def headerPath : InstructionPath :=
  ⟨fun j => ([0x403a8f,0x403a99,0x403aa0,0x403aa7,0x403aaa,0x403ab1,0x403ab8,0x403ac3,0x403acb,
    0x403ad3,0x403adb,0x403ae0,0x403ae6,0x403ae9,0x403aec,0x403af3,0x406580,0x406584,0x406587,
    0x40658c,0x406590,0x406593,0x406595,0x406599,0x40659c,0x40659f] : List (BitVec 64)).getD j 0, 25⟩

/-- The instruction before each path position in address order; the wrapper's entry follows the
call at 0x406579. -/
private def before (j : Fin 25) : Nat :=
  if j.val = 15 then 0x406579 else (headerPath.pc j.val).toNat

set_option maxRecDepth 16384 in
private theorem headerRows : SealTraceRows headerPath before := by unfold SealTraceRows; decide +kernel

private theorem headerPath_fall (j : Fin headerPath.steps) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (prev : s.RIP.toNat = before j) (step : Engine.step P s (.run i) = .next u es)
    (reached : parentAt u (headerPath.pc (j.val+1))) : s.RIP = headerPath.pc j.val := by
  by_cases entry : j.val = 15
  · have wrong : s.RIP = 0x406579 := BitVec.toNat_inj.mp (by simpa [before,entry] using prev)
    obtain ⟨_,_,active,dest,_⟩ := Receive.direct_call_exec (dest := 0x405e1f) inv.endpoint.refined.machine sel
      (by rw [wrong]; decide +kernel) (by rw [wrong]; decide +kernel) step
    obtain ⟨ctx,view,ip⟩ := reached
    cases Option.some.inj ((Control.activeContext active.1 active.2).symm.trans view)
    have atTarget : u.RIP = 0x406580 := ip.trans (by rw [entry]; rfl)
    rw [dest] at atTarget
    contradiction
  · exact BitVec.toNat_inj.mp (by simpa [before,entry] using prev)

theorem headerPath_incoming (coverage : GateTransferCoverage) (machine : Receive.ReachedMachineInv) :
    NoExceptionalIncoming headerPath :=
  seal_trace_incoming coverage machine headerPath before headerRows headerPath_fall

/-- The walk has no exceptional arrival in a history with classified transfers and machine
invariants at its earlier states. -/
theorem headerPath_incoming_on {h s w} (transfers : PriorTransfers h) (machine : ∀ x ∈ h, MachineInv x.before)
    (inv : Invariant installed h s w) : ¬ ExceptionalIncoming h headerPath :=
  seal_trace_incoming_on headerPath before headerRows headerPath_fall transfers machine inv

/-- Magic `ZG1`, kind 0x82 and the body length 0x3639, as the gate stores them in one word. -/
def headerWord : BitVec 64 := 0x393600008231475a

/-- The sixteen bytes in front of the reply record: wire header and reply counter. -/
def replyHeader (n : Nat) : ByteArray :=
  "ZG1".toUTF8.push 0x82 ++ Hpke.be 4 0x3639 ++ Hpke.be 8 n

/-- The stored bytes of a byte-swapped counter are its big-endian encoding. -/
private theorem be8_encoding (n : Nat) (small : n < 2^64) :
    (List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 n))) = (Hpke.be 8 n).data.toList := by
  simp only [Standards.SECG.ECC.Encoding.natToOctets, Array.toList_map, Array.toList_range]
  apply List.map_congr_left
  intro i mem
  have hi : i < 8 := List.mem_range.mp mem
  rw [X86Proofs.storedByte_bswapSpec _ hi]
  apply UInt8.toNat_inj.mp
  simp [storedByte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftRight_eq_div_pow,
    Nat.pow_mul, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide]

/-- The sixteen header bytes from the two stored words, for any 64-bit counter. -/
theorem header_from_words {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    {n : Nat} (small : n < 2^64)
    (first : ∀ i < 8, Control.gateByte s (0x5510e1 + i) = some (storedByte headerWord i))
    (second : ∀ i < 8, Control.gateByte s (0x5510e9 + i) =
      some (storedByte (bswapSpec (BitVec.ofNat 64 n)) i)) :
    bytesAt s 0x5510e1 (replyHeader n) := by
  let wordBytes (x : BitVec 64) := octets ((List.range 8).map (storedByte x))
  obtain ⟨ref, _, sid⟩ := m.user active
  obtain ⟨_, _, _, sp, _, vm, _⟩ := m.images.source
  have h1 : bytesAt s 0x5510e1 (wordBytes headerWord) := by
    apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 8 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x5510e1 + i.val) =
      some (((List.range 8).map (storedByte headerWord))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact first i.val hi
  have h2 : bytesAt s 0x5510e9 (wordBytes (bswapSpec (BitVec.ofNat 64 n))) := by
    apply Receive.bytesAt_of_observed_bytes (Option.get_mem ref.present) (sid ▸ vm)
    intro i
    have hi : i.val < 8 := by simpa [wordBytes, octets] using i.isLt
    change Control.gateByte s (0x5510e9 + i.val) =
      some (((List.range 8).map (storedByte (bswapSpec (BitVec.ofNat 64 n))))[i.val]'(by simpa using hi))
    rw [List.getElem_map, List.getElem_range]
    exact second i.val hi
  have all := Receive.bytesAt_append h1 h2
  have encoded : wordBytes headerWord ++ wordBytes (bswapSpec (BitVec.ofNat 64 n)) = replyHeader n := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [wordBytes, octets, replyHeader, ByteArray.data_append, Array.toList_append]
    rw [be8_encoding n small]
    apply congrArg (· ++ (Hpke.be 8 n).data.toList)
    decide +kernel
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

/-- The bytes the walk watches: the stored counter and the header in front of the record. -/
private def Watched (a : Nat) : Prop := 0x5510d0 ≤ a ∧ a < 0x5510f1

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
  base : j ≤ 4 → t.regValue .rbx = 0x44e040
  magic : j = 1 → t.regValue .rax = headerWord
  first : 2 ≤ j → ∀ k < 8, Control.gateByte t (0x5510e1 + k) = some (storedByte headerWord k)
  counter : 3 ≤ j → ∀ k < 8, Control.gateByte t (0x5510d0 + k) = some (storedByte word k)
  loaded : j = 3 → t.regValue .rax = word
  swapped : j = 4 → t.regValue .rax = bswapSpec word
  second : 5 ≤ j → ∀ k < 8, Control.gateByte t (0x5510e9 + k) = some (storedByte (bswapSpec word) k)
  entry : j = 16 → t.regValue .rsp = 0x4479c8
  stack : 17 ≤ j → j ≤ 22 → t.regValue .rsp = 0x4479b0

/-- A step from position 5 on that keeps the watched bytes and the stack pointer where it is
still in use. -/
private theorem advance {j : Nat} {d : Syntax.Reg} {s u : KernelState} {word : BitVec 64}
    (k : Kept d s u) (bytes : ∀ a, Watched a → Control.gateByte u a = Control.gateByte s a)
    (f : Carried j s word) (plain : 5 ≤ j ∧ j ≠ 15 ∧ j ≠ 16)
    (free : 17 ≤ j → j ≤ 21 → d ≠ .rsp) :
    KernelTables s u ∧ ∃ word, Carried (j+1) u word :=
  ⟨k.tables, word, fun le => by omega, fun eq => by omega,
    fun lo i hi => (bytes (0x5510e1 + i) ⟨by omega, by omega⟩).trans (f.first (by omega) i hi),
    fun lo i hi => (bytes (0x5510d0 + i) ⟨by omega, by omega⟩).trans (f.counter (by omega) i hi),
    fun eq => by omega, fun eq => by omega,
    fun lo i hi => (bytes (0x5510e9 + i) ⟨by omega, by omega⟩).trans (f.second (by omega) i hi),
    fun eq => by omega,
    fun lo hi => (k.regs _ (free (by omega) (by omega)).symm).trans (f.stack (by omega) (by omega))⟩

/-- Session base at the header constant. -/
def HeaderSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x403a8f →
    s.regValue .rbx = 0x44e040

set_option maxRecDepth 16384 in
/-- The carried header and counter bytes at every later position of the path. -/
private theorem carried_on_path (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h headerPath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403a8f →
      s.regValue .rbx = 0x44e040)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) {k : Nat} (past : 0 < k)
    (bound : k ≤ 25) (atPC : parentAt s (headerPath.pc k)) : ∃ word, Carried k s word := by
  refine (historyField_of_path_steps_when (b := headerPath) Q back incoming 0
    (fun j _ t => ∃ word, Carried j t word) (by decide +kernel) ?_ ?_ qh inv past bound atPC).2
  · intro j _ e view f
    obtain ⟨word, f⟩ := f
    exact ⟨word, fun le => (Receive.register_view view _).trans (f.base le),
      fun eq => (Receive.register_view view _).trans (f.magic eq),
      fun lo i hi => (Receive.byte_view view _).trans (f.first lo i hi),
      fun lo i hi => (Receive.byte_view view _).trans (f.counter lo i hi),
      fun eq => (Receive.register_view view _).trans (f.loaded eq),
      fun eq => (Receive.register_view view _).trans (f.swapped eq),
      fun lo i hi => (Receive.byte_view view _).trans (f.second lo i hi),
      fun eq => (Receive.register_view view _).trans (f.entry eq),
      fun lo hi => (Receive.register_view view _).trans (f.stack lo hi)⟩
  intro j _ h t w i u es v q prior on ip prev run after _
  have m := prior.endpoint.refined.machine
  have n : j.val < 25 := j.isLt
  have positions : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
      j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨
      j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨ j.val = 18 ∨ j.val = 19 ∨
      j.val = 20 ∨ j.val = 21 ∨ j.val = 22 ∨ j.val = 23 ∨ j.val = 24 := by omega
  rcases positions with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  all_goals rw [p] at ip prev ⊢
  · -- 0x403a8f: RAX becomes the header word
    obtain ⟨eff, _⟩ := F4011a0P10.row403a8f.step m on ip run
    have k := kept_of_effect (d := .rax) eff rfl
    have base := source q prior on ip
    have val : u.regValue .rax = headerWord := eff.writes
    exact ⟨k.tables, 0, fun _ => (k.regs _ (by decide)).trans base, fun _ => val,
      fun lo => by omega, fun lo => by omega, fun eq => by omega, fun eq => by omega,
      fun lo => by omega, fun eq => by omega, fun lo => by omega⟩
  · -- 0x403a99: magic, kind and body length
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403a99.step m on ip run
    have k := kept_of_effect (d := .rcx) eff rfl
    have base := f.base (by omega)
    have stored : memLoad u.external (t.regValue .rbx + (0x1030a1 : BitVec 32).signExtend 64) 64 =
        t.regValue .rax := eff.writes
    have place : t.regValue .rbx + (0x1030a1 : BitVec 32).signExtend 64 = 0x5510e1 := by
      rw [base]; decide
    rw [place, f.magic rfl] at stored
    exact ⟨k.tables, word, fun _ => (k.regs _ (by decide)).trans base, fun eq => by omega,
      fun _ => Receive.stored_word_bytes after.endpoint.refined.machine
        (Receive.selected_of_tables on k.tables) 0x5510e1 _ stored (by decide) (by decide),
      fun lo => by omega, fun eq => by omega, fun eq => by omega, fun lo => by omega,
      fun eq => by omega, fun lo => by omega⟩
  · -- 0x403aa0: RAX becomes the stored counter
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aa0.step m on ip run
    have k := kept_of_effect (d := .rax) eff rfl
    have base := f.base (by omega)
    have val : u.regValue .rax =
        memLoad t.external (t.regValue .rbx + (0x103090 : BitVec 32).signExtend 64) 64 := eff.writes
    have place : t.regValue .rbx + (0x103090 : BitVec 32).signExtend 64 = 0x5510d0 := by
      rw [base]; decide
    rw [place] at val
    have same := unwritten W4011a0P10.write403aa0 prior on ip run
    exact ⟨k.tables, memLoad t.external 0x5510d0 64,
      fun _ => (k.regs _ (by decide)).trans base, fun eq => by omega,
      fun _ i hi => (same _).trans (f.first (by omega) i hi),
      fun _ i hi => (same _).trans (Receive.stored_word_bytes m on 0x5510d0 _ rfl (by decide) (by decide) i hi),
      fun _ => val, fun eq => by omega, fun lo => by omega, fun eq => by omega, fun lo => by omega⟩
  · -- 0x403aa7: the counter in big-endian byte order
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aa7.step m on ip run
    have k := kept_of_effect (d := .rax) eff rfl
    have val : u.regValue .rax = bswapSpec (t.regValue .rax) := eff.writes
    have same := unwritten W4011a0P10.write403aa7 prior on ip run
    exact ⟨k.tables, word, fun _ => (k.regs _ (by decide)).trans (f.base (by omega)),
      fun eq => by omega, fun _ i hi => (same _).trans (f.first (by omega) i hi),
      fun _ i hi => (same _).trans (f.counter (by omega) i hi), fun eq => by omega,
      fun _ => by rw [val, f.loaded rfl], fun lo => by omega, fun eq => by omega, fun lo => by omega⟩
  · -- 0x403aaa: the reply counter, big-endian, after the wire header
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aaa.step m on ip run
    have k := kept_of_effect (d := .rcx) eff rfl
    have base := f.base (by omega)
    have stored : memLoad u.external (t.regValue .rbx + (0x1030a9 : BitVec 32).signExtend 64) 64 =
        t.regValue .rax := eff.writes
    have place : t.regValue .rbx + (0x1030a9 : BitVec 32).signExtend 64 = 0x5510e9 := by
      rw [base]; decide
    rw [place, f.swapped rfl] at stored
    have frame : ∀ a, a < 0x5510e9 ∨ 0x5510e9 + 8 ≤ a → Control.gateByte u a = Control.gateByte t a := by
      intro a apart
      refine (W4011a0P10.write403aaa prior on ip run).1 a (misses (lo := 0x5510e9) ?_ (by decide) apart)
      change (t.regValue .rbx + 0x1030a9).toNat = 0x5510e9
      rw [base]; decide
    exact ⟨k.tables, word, fun le => by omega, fun eq => by omega,
      fun _ i hi => (frame _ (by omega)).trans (f.first (by omega) i hi),
      fun _ i hi => (frame _ (by omega)).trans (f.counter (by omega) i hi),
      fun eq => by omega, fun eq => by omega,
      fun _ => Receive.stored_word_bytes after.endpoint.refined.machine
        (Receive.selected_of_tables on k.tables) 0x5510e9 _ stored (by decide) (by decide),
      fun eq => by omega, fun lo => by omega⟩
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ab1.step m on ip run
    exact advance (kept_of_effect (d := .rbx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ab1 prior on ip run a) f (by omega) (by omega)
  · -- 0x403ab8: the nonce's domain word, on the phase stack
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ab8.step m on ip run
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by omega)
    refine (W4011a0P10.write403ab8 prior on ip run).1 a (misses (lo := 0x447bb0) (by decide) (by decide) ?_)
    unfold Watched at watched; omega
  · -- 0x403ac3: the nonce's counter word, on the phase stack
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ac3.step m on ip run
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by omega)
    refine (W4011a0P10.write403ac3 prior on ip run).1 a (misses (lo := 0x447bb4) (by decide) (by decide) ?_)
    unfold Watched at watched; omega
  · -- 0x403acb: the plaintext length goes to the top of the frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403acb.step m on ip run
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by omega)
    refine (W4011a0P10.write403acb prior on ip run).1 a (misses (lo := 0x4479d0) (by decide) (by decide) ?_)
    unfold Watched at watched; omega
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ad3.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ad3 prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403adb.step m on ip run
    exact advance (kept_of_effect (d := .rcx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403adb prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae0.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae0 prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae6.step m on ip run
    exact advance (kept_of_effect (d := .rdi) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae6 prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403ae9.step m on ip run
    exact advance (kept_of_effect (d := .r8) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403ae9 prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F4011a0P10.row403aec.step m on ip run
    exact advance (kept_of_effect (d := .rdx) eff rfl)
      (fun a _ => unwritten W4011a0P10.write403aec prior on ip run a) f (by omega) (by omega)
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
    exact ⟨tables, word, fun le => by omega, fun eq => by omega,
      fun _ i hi => (bytes (0x5510e1 + i) ⟨by omega, by omega⟩).trans (f.first (by omega) i hi),
      fun _ i hi => (bytes (0x5510d0 + i) ⟨by omega, by omega⟩).trans (f.counter (by omega) i hi),
      fun eq => by omega, fun eq => by omega,
      fun _ i hi => (bytes (0x5510e9 + i) ⟨by omega, by omega⟩).trans (f.second (by omega) i hi),
      fun _ => top, fun lo => by omega⟩
  · -- 0x406580: the wrapper's frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406580.step m on ip run
    have k := kept_of_effect (d := .rsp) eff rfl
    have moved : u.regValue .rsp = t.regValue .rsp - 0x18 := eff.writes
    have same := unwritten W406580.write406580 prior on ip run
    exact ⟨k.tables, word, fun le => by omega, fun eq => by omega,
      fun _ i hi => (same _).trans (f.first (by omega) i hi),
      fun _ i hi => (same _).trans (f.counter (by omega) i hi),
      fun eq => by omega, fun eq => by omega,
      fun _ i hi => (same _).trans (f.second (by omega) i hi),
      fun eq => by omega, fun _ _ => by rw [moved, f.entry rfl]; decide⟩
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406584.step m on ip run
    exact advance (kept_of_effect (d := .r10) eff rfl)
      (fun a _ => unwritten W406580.write406584 prior on ip run a) f (by omega) (fun _ _ => by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406587.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl)
      (fun a _ => unwritten W406580.write406587 prior on ip run a) f (by omega) (fun _ _ => by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row40658c.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W406580.write40658c prior on ip run a) f (by omega) (fun _ _ => by decide)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406590.step m on ip run
    exact advance (kept_of_effect (d := .rax) eff rfl)
      (fun a _ => unwritten W406580.write406590 prior on ip run a) f (by omega) (fun _ _ => by decide)
  · -- 0x406593: the capacity branch changes no register
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨_, ext, gpr, _⟩ := Receive.jumpForm_step_exact (.jcc8 7 0x1c) m on
      (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) (by rw [ip]; decide +kernel) run
    have k : Kept .rax t u := ⟨by unfold KernelTables; rw [ext], fun r _ => by
      unfold X86.State.regValue; simp only [gpr]⟩
    exact advance k (fun a _ => unwritten W406580.write406593 prior on ip run a) f (by omega)
      (fun _ _ => by decide)
  · -- 0x406595: the output-length slot of the wrapper's frame
    obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406595.step m on ip run
    have rsp := f.stack (by omega) (by omega)
    refine advance (kept_of_effect (d := .rcx) eff rfl) (fun a watched => ?_) f (by omega) (by omega)
    refine (W406580.write406595 prior on ip run).1 a (misses (lo := 0x4479b0) ?_ (by decide) ?_)
    · change (t.regValue .rsp + 0x0).toNat = 0x4479b0
      rw [rsp]; decide
    · unfold Watched at watched; omega
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row406599.step m on ip run
    exact advance (kept_of_effect (d := .rsi) eff rfl)
      (fun a _ => unwritten W406580.write406599 prior on ip run a) f (by omega) (by omega)
  · obtain ⟨word, f⟩ := prev (by omega)
    obtain ⟨eff, _⟩ := F406580.row40659c.step m on ip run
    exact advance (kept_of_effect (d := .r9) eff rfl)
      (fun a _ => unwritten W406580.write40659c prior on ip run a) f (by omega) (by omega)

/-- At the wrapper's AES call the sixteen bytes in front of the reply record are the wire header
of a reply frame and the reply counter. -/
theorem replySealHeader_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (incoming : ∀ {h s w}, Q h → Invariant installed h s w → ¬ ExceptionalIncoming h headerPath)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x403a8f →
      s.regValue .rbx = 0x44e040)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    bytesAt s 0x5510e1 (replyHeader w.next) := by
  obtain ⟨word, f⟩ := carried_on_path Q back incoming source qh inv (k := 25) (by decide) (by decide)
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
    exact Option.some.inj ((f.counter (by decide) k hk).symm.trans seen)
  subst same
  exact header_from_words m sel bound (f.first (by decide)) (f.second (by decide))

/-- At the wrapper's AES call the sixteen bytes in front of the reply record are the wire header
of a reply frame and the reply counter. -/
theorem replySealHeader_of_source (coverage : GateTransferCoverage)
    (machine : Receive.ReachedMachineInv) (source : HeaderSource) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40659f) :
    bytesAt s 0x5510e1 (replyHeader w.next) :=
  replySealHeader_when (fun _ => True) (fun _ => trivial) (fun _ iv => headerPath_incoming coverage machine iv)
    (fun _ prior sel pc => source prior sel pc) trivial inv sel pc

/-- The session base at 0x403a8f of one state, from its selected-table clause. -/
theorem headerSource_of_holds {h s} (sel : Control.selected s) (pc : s.RIP = 0x403a8f)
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

/-- The session base is the table's `sessionBlock` row at 0x403a8f. -/
theorem headerSource_of_table (table : SelectedTable) : HeaderSource := by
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
