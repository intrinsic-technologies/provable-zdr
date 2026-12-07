import ProvableZdr.Gate.Proof.Crypto.BodyDeployment
import LinuxUserProofs.Process.SyscallPrefix

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate CryptoBridge X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge

attribute [local instance] bodyBindings

private theorem registeredSaves (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) :
    ∀ j : Fin w.saves.length,
      ((keyBodyTable w key).lookup (w.text.base + (w.offset + w.saves[j].1))).isSome = true := by
  cases w <;> first | exact False.elim (key rfl) | dsimp only [keyBodyTable]; clear key; decide +kernel

/-- Every register save in the six measured prologues selects its actual instruction row. -/
theorem keySaveRow (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm)
    (j : Fin w.saves.length) :
    ∃ row, (keyBodyTable w key).lookup (w.text.base + (w.offset + w.saves[j].1)) = some row ∧
      row.bytes = w.saves[j].2.bytes := by
  obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp (registeredSaves w key j)
  exact ⟨row, found, Option.some.inj ((BodyTable.at_pc found).2.symm.trans (w.saveSite j).instruction)⟩

/-- Address after exactly `n` save instructions. SEC1 saves three registers,
and the other key wrappers save six. -/
def saveOffset (w : Wrapper) (n : Nat) : Nat :=
  ((w.saves.take n).map (fun item => item.2.bytes.length)).sum

def savePC (w : Wrapper) (n : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (w.text.base + (w.offset + saveOffset w n))

private theorem positions (w : Wrapper) : ∀ j : Fin w.saves.length,
    (savePC w j.val).toNat = w.text.base + (w.offset + w.saves[j].1) ∧
    savePC w j.val + BitVec.ofNat 64 w.saves[j].2.bytes.length = savePC w (j.val + 1) ∧
    8 * j.val + 8 ≤ w.stackBudget ∧ refusalFree w.saves[j].2.bytes = true ∧
    0 < w.saves[j].2.bytes.length ∧ w.saves[j].2.bytes.length < 2^32 := by
  cases w <;> decide +kernel

private theorem away (w : Wrapper) (j : Fin w.saves.length) {x}
    (member : x ∈ codeRange (savePC w j.val) w.saves[j].2.bytes) :
    x.1.toNat < 0x408000 ∨ 0x555000 ≤ x.1.toNat := by
  obtain ⟨b, rfl⟩ := (mem_codeRange_iff _ _ _).mp member
  have checked (y : Wrapper) : ∀ (k : Fin y.saves.length) (b : Fin y.saves[k].2.bytes.length),
      let a := (savePC y k.val + BitVec.ofNat 64 b.val).toNat
      a < 0x408000 ∨ 0x555000 ≤ a := by cases y <;> decide +kernel
  exact checked w j b

private def slot (sp n : Nat) : BitVec 64 := BitVec.ofNat 64 (sp - 8 * (n + 1))

def saveStackRange (w : Wrapper) (sp a : Nat) : Prop :=
  sp - w.stackBudget ≤ a ∧ a < sp

private theorem slotCovered {w sp} (j : Fin w.saves.length) (room : w.stackBudget ≤ sp)
    (spLow : sp < 2^47) {a} (hit : (Component.mem (slot sp j.val) 8).Covers a) :
    saveStackRange w sp a.toNat := by
  obtain ⟨k, hk, rfl⟩ := hit
  have depth := (positions w j).2.2.1
  simp only [slot, saveStackRange, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Facts needed at each save boundary. All saved instruction bytes and the writable
slots are established once at entry and preserved by the preceding register saves. -/
structure KeySaveState (w : Wrapper) (sp : Nat) (watch : BitVec 64 → Prop)
    (n : Nat) (r : RamState) (s : KernelState) : Prop where
  pc : s.RIP = savePC w n
  position : (stackPtr s).toNat + 8 * n = sp
  observed : Ascon.AtCPU watch r s
  readyRam : ReadyToStep r
  readyLinux : ReadyToStepAt 0 false s
  ramCode : ∀ j : Fin w.saves.length, CodeIn (codeRange (savePC w j.val) w.saves[j].2.bytes) r
  linuxCode : ∀ j : Fin w.saves.length, CodeIn (codeRange (savePC w j.val) w.saves[j].2.bytes) s
  ramSlots : ∀ j : Fin w.saves.length, MemWritable r (slot sp j.val) 8
  stack : WritableData (LinuxUserProofs.Memory.space s.external) s.external.backing (sp - w.stackBudget, w.stackBudget + 8)
  solo : Solo pid1 s
  userSpace : ∀ t, s.external.task? pid1 = some t → (s.external.space? t.space).isSome
  separate : SeparateBacking (LinuxUserProofs.Memory.space s.external)

/-- Step the measured register save, keeping its actual row and the next live state. -/
theorem KeySaveState.stepRow {w sp watch r s} (key : (operation w).2.image ≠ .aesGcm)
    (j : Fin w.saves.length) (live : KeySaveState w sp watch j.val r s)
    (lo : 0x408000 + w.stackBudget ≤ sp) (hi : sp ≤ 0x555000) (i : StepInputs) :
    ∃ row t u, (keyBodyTable w key).lookup s.RIP.toNat = some row ∧ Machine.step r = some (.next t) ∧
      Ordinary pid1 s i u ∧ (row.effect (attemptState s i.bits)).Holds s u ∧
      t.external = (applyWrites r (row.writes s i)).external ∧ HoldsBytes r.external r.RIP.toNat row.bytes ∧
      CodeIn (codeRange s.RIP row.bytes) s ∧ FootprintFrame (row.writes s i) (saveStackRange w sp) s u ∧
      KeySaveState w sp watch (j.val+1) t u := by
  let x := w.saves[j].2
  obtain ⟨pos, next, depth, free, len⟩ := positions w j
  obtain ⟨row, register, bytes⟩ := keySaveRow w key j
  have found : (keyBodyTable w key).lookup s.RIP.toNat = some row := by rw [live.pc, pos]; exact register
  have pc := BitVec.toNat_inj.mp (BodyTable.at_pc found).1
  have ptr := live.position
  have le : (8 : BitVec 64) ≤ stackPtr s := by change 8 ≤ (stackPtr s).toNat; omega
  have sl : pushAddr s = slot sp j.val := by
    apply BitVec.toNat_inj.mp
    rw [pushAddr, BitVec.toNat_sub_of_le le, slot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (stackPtr s).toNat - 8 = _
    omega
  have sr : pushAddr r = pushAddr s := congrArg (fun g => g[gprIndex 4] - (8 : BitVec 64)) live.observed.regs
  have wr := live.ramSlots j
  have preR : DataPushPre row.pc r := by
    refine ⟨live.observed.rip.trans pc.symm, ?_⟩
    rw [sr, sl]
    exact ⟨wr.low, wr.mem, wr.tables⟩
  have pre := saveGuard w j sp live.stack (by omega) (by omega) live.position i
  have ck : CodeIn (codeRange s.RIP x.bytes) s := live.pc ▸ live.linuxCode j
  have allow := refusal_of_codeAt s _ free (fun b hb => (ck _ (mem_codeRange _ _ b hb)).2) (ck.below len.1 len.2)
  obtain ⟨task, foundTask, user⟩ := live.solo.user
  obtain ⟨ref, selected, _⟩ := userExecution?_of live.solo.current foundTask user (live.userSpace _ foundTask)
  have codeR : CodeIn (codeRange row.pc row.bytes) r := by rw [bytes, pc, live.pc]; exact live.ramCode j
  have rawBytes : HoldsBytes r.external r.RIP.toNat row.bytes := by
    intro b hb
    have same : r.RIP = row.pc := live.observed.rip.trans pc.symm
    rw [same, BitVec.ofNat_add, BitVec.ofNat_toNat]
    exact (codeR _ (mem_codeRange _ _ b hb)).2
  obtain ⟨t, u, rs, ks, obs, rt, ku, _, er, ek, ip, ip', _, rp, frame⟩ :=
    row.stepSave x bytes i live.readyRam codeR
      preR ref selected live.observed (flags := fun _ => False) (fun _ h => h.elim) live.readyLinux.of_inputs
      (pc ▸ bytes ▸ ck) (pc ▸ pre) allow
      (fun _ hit => slotCovered j (by omega) (by omega) (sl ▸ hit))
      (fun a _ => live.separate.noWriteAlias _ a) (fun _ _ a _ => live.separate.noWriteAlias _ a)
  refine ⟨row, t, u, found, rs, ks, ek, saveRowMemory row x bytes i live.observed.regs live.readyRam codeR preR rs,
    rawBytes, bytes.symm ▸ ck, frame, ?_⟩
  have space : LinuxUserProofs.Memory.space u.external = LinuxUserProofs.Memory.space s.external := by
    rw [frame.tables]; rfl
  have noCode (k : Fin w.saves.length) (a) (h : a ∈ codeRange (savePC w k.val) w.saves[k].2.bytes) :
      ¬ saveStackRange w sp a.1.toNat := by
    have := away w k h
    unfold saveStackRange
    omega
  refine ⟨?_, ?_, obs, rt, ku, ?_, ?_, ?_, ?_, live.solo.of_tables frame.tables, ?_, space ▸ live.separate⟩
  · rw [ip', ip, pc, live.pc, bytes, next]
  · rw [rp, pushAddr, BitVec.toNat_sub_of_le le]
    change (stackPtr s).toNat - 8 + 8 * (j.val + 1) = sp
    omega
  · intro k
    apply CodeIn.of_agreesExcept er.agrees _ (live.ramCode k)
    intro a member c hc hit
    rw [row.ramStack.save x bytes] at hc
    change c ∈ (pushR64Effect row.pc x.bytes.length x.source r).components at hc
    rw [pushR64Effect_components] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · cases hit
    · exact noCode k a member (slotCovered j (by omega) (by omega) (sr.trans sl ▸ hit))
    · cases hit
  · intro k a member
    obtain ⟨low, m, lookup, exe, val⟩ := live.linuxCode k a member
    refine ⟨low, m, space ▸ lookup, exe, ?_⟩
    exact (frame.bytes a.1 (noCode k a member)).trans val
  · intro k
    have h := live.ramSlots k
    exact ⟨h.low, fun b hb => er.agrees.grow _ (h.mem b hb), h.tables⟩
  · have cursor := congrArg (fun k : KernelData => k.backing.nextPage) frame.exactMem
    rw [BodyRule.writes, row.stack.save x bytes] at cursor
    have alloc : u.external.backing.nextPage = s.external.backing.nextPage :=
      cursor.trans (nextPage_memStore ..)
    intro a ha
    obtain ⟨m, page, lookup, backed, bound, kind, perms⟩ := live.stack a ha
    exact ⟨m, page, space ▸ lookup, backed, alloc ▸ bound, kind, perms⟩
  · intro task lookup
    rw [frame.tables] at lookup ⊢
    exact live.userSpace _ lookup

/-- Step the measured register save, keeping its actual row and the next live state. -/
theorem KeySaveState.step {w sp watch r s} (key : (operation w).2.image ≠ .aesGcm)
    (j : Fin w.saves.length) (live : KeySaveState w sp watch j.val r s)
    (lo : 0x408000 + w.stackBudget ≤ sp) (hi : sp ≤ 0x555000) (i : StepInputs) :
    ∃ row t u, (keyBodyTable w key).lookup s.RIP.toNat = some row ∧ Machine.step r = some (.next t) ∧
      Ordinary pid1 s i u ∧ FootprintFrame (row.writes s i) (saveStackRange w sp) s u ∧
      KeySaveState w sp watch (j.val+1) t u := by
  obtain ⟨row, t, u, found, rs, ks, _, _, _, _, frame, next⟩ := live.stepRow key j lo hi i
  exact ⟨row, t, u, found, rs, ks, frame, next⟩

/-- The narrow stack frame also gives the certificate's full caller frame for the
same evaluated writes. -/
theorem saveCallerFrame {w sp ws s u} (h : FootprintFrame ws (saveStackRange w sp) s u)
    (output : Nat × Nat) {callerSP} (caller : sp ≤ callerSP) :
    FootprintFrame ws (w.writeFootprint output sp callerSP) s u := by
  have includes (a) (member : saveStackRange w sp a) : w.writeFootprint output sp callerSP a :=
    .inr (.inl ⟨member.1, Nat.lt_of_lt_of_le member.2 caller⟩)
  exact ⟨h.tables, h.exactMem, fun wr hw a hit => includes _ (h.addresses _ hw _ hit),
    fun a outside => h.bytes a (fun member => outside (includes _ member))⟩

/-- An accepted peer decision between any two saves preserves the complete live
state without consuming a bare instruction or advancing the prologue index. -/
theorem KeySaveState.peer {w sp watch n r s u d es} (live : KeySaveState w sp watch n r s)
    (other : ∀ i, d = .run i → s.external.current ≠ some pid1)
    (run : LinuxUser.Engine.step LinuxUser.Machine.Profile.platform s d = .next u es) :
    KeySaveState w sp watch n r u := by
  obtain view | impossible := (live.solo.interleaving (fun _ _ => False)) other run
  · refine ⟨?_, ?_, view.active live.observed, live.readyRam, ?_, live.ramCode, ?_, live.ramSlots,
      ?_, view.solo live.solo, ?_, view.space ▸ live.separate⟩
    · exact (congrArg (fun k : KernelState => k.RIP) view.cpu).trans live.pc
    · exact (congrArg (fun k : KernelState => (stackPtr k).toNat + 8*n) view.cpu).trans live.position
    · rw [view.cpu]
      exact EngineProjection.ready_replaceKernel _ _ _ _ live.readyLinux
    · intro j a h
      obtain ⟨low, m, lookup, perm, val⟩ := live.linuxCode j a h
      exact ⟨low, m, view.space ▸ lookup, perm, by
        change LinuxUserProofs.Memory.byte _ _ _ = _
        rw [view.space, view.backing]
        exact val⟩
    · rw [view.space, view.backing]
      exact live.stack
    · intro t ht
      simp only [KernelData.task?, view.tasks] at ht
      simpa only [KernelData.space?, view.spaces] using live.userSpace _ ht
  · exact False.elim impossible

private theorem ramSlices (w : Wrapper) :
    ∀ j : Fin w.saves.length,
      let off := w.offset + saveOffset w j.val
      let bs := w.saves[j].2.bytes
      match w with
      | .secretKey | .publicKey | .sec1 | .ecdh => off + bs.length ≤ 118431 ∧ P256.Spec.Program.Extracted.textBytes.toListFrom off bs.length = bs
      | .extract | .expand => off + bs.length ≤ 115149 ∧ Hkdf.Spec.Program.Extracted.textBytes.toListFrom off bs.length = bs
      | .openGcm | .sealGcm => True := by
  cases w <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem ramSaves (w : Wrapper) {r args} (valid : (operation w).2.valid r args)
    (key : (operation w).2.image ≠ .aesGcm) (j : Fin w.saves.length) :
    CodeIn (codeRange (savePC w j.val) w.saves[j].2.bytes) r := by
  have measured := ramSlices w j
  unfold savePC
  rw [BitVec.ofNat_add]
  cases w with
  | secretKey | publicKey | sec1 | ecdh =>
    obtain ⟨_, pre⟩ := valid
    exact P256.Proofs.Program.programText_slice (P256.Proofs.Program.programLoaded_codeIn pre.programLoaded)
      _ _ measured.1 measured.2
  | extract | expand =>
    obtain ⟨_, pre⟩ := valid
    exact Hkdf.Proofs.Common.Machine.programText_slice
      (Hkdf.Proofs.Common.Machine.programLoaded_codeIn pre.programLoaded) _ _ measured.1 measured.2
  | openGcm | sealGcm => exact False.elim (key rfl)

theorem initialSaves {h cursor e ret r} (w : Wrapper) (args : (operation w).1)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after r)
    (endpoint : Endpoint installed h e.before cursor) (call : CryptoCall (operation w).2.image e ret)
    (entry : e.after.RIP.toNat = (operation w).2.entry) (d : Deployment e)
    (machine : MachineReady r) (valid : (operation w).2.valid r args) :
    let sp := (stackPtr e.after).toNat
    0x408000 + w.stackBudget ≤ sp ∧ sp ≤ 0x555000 ∧ KeySaveState w sp v.watch 0 r e.after := by
  intro sp
  have cap : w.stackBudget ≤ 4104 := by cases w <;> decide
  have pushed : sp + 8 = (stackPtr e.before).toNat := call.stack
  have bounds : 0x408000 + w.stackBudget ≤ sp ∧ sp ≤ 0x555000 := by
    rcases call.callerStack endpoint.refined.machine.dispatcher with h | h <;>
      rw [h] at pushed <;> dsimp [Control.phaseSP] at pushed <;> omega
  have stk := stackOfValid w valid
  have spEq : stackPtr r = stackPtr e.after := v.registers .rsp
  have avoid : (Prelude.Stack.region r w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables := by
    intro a mem tab
    change (stackPtr r).toNat - w.stackBudget ≤ a.toNat ∧ _ at mem
    change 0x1000 ≤ a.toNat ∧ a.toNat < 0x1000 + 0x2000 at tab
    rw [spEq] at mem
    change sp - w.stackBudget ≤ a.toNat ∧ _ at mem
    omega
  refine ⟨bounds.1, bounds.2, ?_, by rfl, ?_, P256.Proofs.Program.readyToStep machine.2 machine.1,
    d.ready, ramSaves w valid key, fun k => saveCodeAt w k (d.text w) (positions w k).1,
    ?_, d.stack w, d.solo, ?_, d.separate⟩
  · have same (y : Wrapper) : (operation y).2.entry = (savePC y 0).toNat := by cases y <;> decide +kernel
    exact BitVec.toNat_inj.mp (entry.trans (same w))
  · refine ⟨v.rip, v.gpr, v.direction, ?_⟩
    simpa [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?,
      d.solo.current, v.pid, v.vm] using v.bytes
  · intro j
    have fits := (positions w j).2.2.1
    have used : 8*(j.val+1) ≤ w.stackBudget := by omega
    have wr := P256.Proofs.Program.stack_sub_writable8 stk avoid used (by omega)
    have addr : stackPtr r - BitVec.ofNat 64 (8*(j.val+1)) = slot sp j.val := by
      apply BitVec.toNat_inj.mp
      rw [P256.Proofs.Program.stack_sub_toNat stk used, spEq]
      change sp - 8*(j.val+1) = (sp - 8*(j.val+1)) % 2^64
      omega
    exact addr ▸ wr
  · intro t ht
    obtain rfl := Option.some.inj (ht.symm.trans v.pid)
    simp [v.vm]

end ProvableZdr.Gate.Proof.Crypto
