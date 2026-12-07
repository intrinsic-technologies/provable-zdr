import ProvableZdr.Gate.Contracts.Receive.LoadSlot

/-! Generic dispatcher-block provenance for the crypto CALL sites.

`block_after` locates, in the history ending anywhere along a protected dispatcher block, the
edge that ran a chosen instruction of the block, and carries any observation kept by the later
instructions (and by interleaved decisions) from just after that edge to the end. The step
helpers supply the per-instruction frames: fixed-RSP stores keep every byte outside their range
and every register; measured register moves keep memory. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open X86Proofs.Lift CallSetup CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- In a history that ends at position `k` of a protected dispatcher block, the edge that ran the
block's instruction `q` exists. Every observation kept by the block's later instructions and by
interleaved decisions has, at the end, its value just after that edge. -/
theorem block_after_on {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    {block : InstructionPath} (incoming : ¬ ExceptionalIncoming h block)
    (away : ∀ j < block.steps, block.pc (j+1) ≠ 0x400000) {k : Nat} (bound : k ≤ block.steps)
    (pos : s.RIP = block.pc k)
    {A B : List (BitVec 64)} {q : BitVec 64} (measured : (List.range k).map block.pc = A ++ q :: B)
    (outside : ¬ ChildWindow q.toNat) {α : Type} (f : KernelState → α)
    (keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP ∈ B → KernelTables s u ∧ f u = f s)
    (view : ∀ {s u}, SameProcessView s u → f u = f s) :
    ∃ front x back i hist hist', h = front ++ x :: back ∧ parentInstruction x = some q ∧
      x.decision = .run i ∧ Control.MachineControl hist x.before ∧ Control.selected x.before ∧
      x.before.RIP = q ∧ Engine.step P x.before (.run i) = .next x.after x.events ∧
      Control.MachineControl hist' x.after ∧
      (KernelTables x.before x.after → Control.selected x.after ∧ f s = f x.after) := by
  have here : parentAt s (block.pc k) := ⟨_,Control.activeContext active.1 active.2,pos⟩
  obtain ⟨pre,suffix,split,seq⟩ := noExceptional_history incoming inv away bound here
  rw [measured] at seq
  obtain ⟨l1,l2,rfl,_,seqQ⟩ := List.filterMap_eq_append_iff.mp seq
  obtain ⟨idle,x,back,rfl,_,xRan,seqB⟩ := List.filterMap_eq_cons_iff.mp seqQ
  have splitX : h = (pre ++ l1 ++ idle) ++ x :: back := by rw [split]; simp
  obtain ⟨i,hist,run,m,sel,ip,solo,step,path⟩ := parent_edge inv splitX xRan outside
  have archX := archive_suffix inv (front := pre ++ l1 ++ idle ++ [x]) (back := back)
    (by rw [split]; simp)
  have after : ∃ hist', Control.MachineControl hist' x.after := by
    cases back with
    | nil =>
      cases path
      exact ⟨_,inv.endpoint.refined.machine⟩
    | cons z rest =>
      have zx : z.before = x.after := dispatcher_path_head path
      obtain ⟨hz,mz⟩ := archX z List.mem_cons_self
      exact ⟨hz, zx ▸ mz⟩
  obtain ⟨hist',m'⟩ := after
  refine ⟨_,x,back,i,hist,hist',splitX,xRan,run,m,sel,ip,step,m',fun tables => ?_⟩
  have solo' := solo.of_tables tables
  obtain ⟨t,found,user⟩ := solo'.user
  refine ⟨⟨solo'.current,by simp [found,user,Task.Phase.isUser]⟩,?_⟩
  exact (solo_path_keeps path solo' archX B
    (fun e mem ip ran => by rw [←seqB]; exact List.mem_filterMap.mpr ⟨e,mem,ran⟩) f keep view).1

theorem block_after {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    {block : InstructionPath} (incoming : NoExceptionalIncoming block)
    (away : ∀ j < block.steps, block.pc (j+1) ≠ 0x400000) {k : Nat} (bound : k ≤ block.steps)
    (pos : s.RIP = block.pc k)
    {A B : List (BitVec 64)} {q : BitVec 64} (measured : (List.range k).map block.pc = A ++ q :: B)
    (outside : ¬ ChildWindow q.toNat) {α : Type} (f : KernelState → α)
    (keep : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      Engine.step P s (.run i) = .next u es → s.RIP ∈ B → KernelTables s u ∧ f u = f s)
    (view : ∀ {s u}, SameProcessView s u → f u = f s) :
    ∃ front x back i hist hist', h = front ++ x :: back ∧ parentInstruction x = some q ∧
      x.decision = .run i ∧ Control.MachineControl hist x.before ∧ Control.selected x.before ∧
      x.before.RIP = q ∧ Engine.step P x.before (.run i) = .next x.after x.events ∧
      Control.MachineControl hist' x.after ∧
      (KernelTables x.before x.after → Control.selected x.after ∧ f s = f x.after) :=
  block_after_on inv active (incoming inv) away bound pos measured outside f keep view

/-- A fixed-RSP dispatcher store outside a watched window keeps that window and the tables. -/
theorem store_keeps_window {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (row : DispatcherStore) (site : s.RIP.toNat = row.pc)
    (listed : row.pc ∈ dispatcherLocalStores.map DispatcherStore.pc) {lo len : Nat}
    (apart : row.offset + row.width ≤ lo ∨ lo + len ≤ row.offset)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ ∀ j < len,
      Control.gateByte u (0x4479d0 + lo + j) = Control.gateByte s (0x4479d0 + lo + j) := by
  have backing := dispatcher_local_backing m active (by rw [site]; exact listed) run
  refine ⟨by unfold KernelTables; rw [backing], fun j hj => gateByte_of_store_list m active backing ?_⟩
  intro x mem eq
  obtain ⟨a,n,inRange,k,hk,addr⟩ := pid1StoreRange_of_byte mem
  rw [row.range s i site, List.mem_singleton] at inRange
  cases inRange
  have sp : (s.regValue .rsp).toNat = 0x4479d0 :=
    m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl (by
      change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4
      rw [site]; exact row.body))
  have small := row.locals
  rw [addr] at eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, sp, Nat.reducePow] at eq
  omega

/-- A measured store whose effect writes only memory keeps every register and the tables. -/
theorem store_keeps_registers {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = row.pc) (run : Engine.step P s (.run i) = .next u es)
    (regs : ∀ (t : KernelState) (n : BitVec 5), Component.reg n ∉ (row.effect t).components) :
    KernelTables s u ∧ ∀ r : Syntax.Reg, u.regValue r = s.regValue r := by
  have result := row.step m active pc run
  refine ⟨by unfold KernelTables; rw [result.2], fun r => ?_⟩
  exact result.1.agrees.agree (.reg ⟨r.fin.val, by have := r.fin.isLt; omega⟩) (regs _ _) rfl

/-- A measured register assignment (a row of `abiRegisterMoves`) keeps memory and the tables. -/
theorem move_keeps {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (row : RegisterMove) (member : row ∈ abiRegisterMoves) (pc : s.RIP.toNat = row.pc)
    (run : Engine.step P s (.run i) = .next u es) :
    KernelTables s u ∧ u.external = s.external ∧ u.GPR[gprIndex row.dst] = row.src.value s ∧
      ∀ n : BitVec 5, n ≠ row.dst → u.GPR[gprIndex n] = s.GPR[gprIndex n] := by
  obtain ⟨v,ran,_,dst,ext,others,_⟩ := register_step m active row member pc i
  obtain rfl := (Step.Result.next.inj (ran.symm.trans run)).1
  exact ⟨by unfold KernelTables; rw [ext],ext,dst,others⟩

/-- Eight bytes written by a 64-bit store in gate BSS, read back through PID 1's mapping. -/
theorem stored_word_bytes {h u} (m : Control.MachineControl h u) (active : Control.selected u)
    (a : Nat) (word : BitVec 64) (read : memLoad u.external (BitVec.ofNat 64 a) 64 = word)
    (lo : 0x408000 ≤ a) (hi : a + 8 ≤ 0x554728) :
    ∀ j < 8, Control.gateByte u (a + j) = some (storedByte word j) := by
  intro j hj
  have small : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt (by omega)
  have byte := weights_bss_word_byte m active (BitVec.ofNat 64 a) word read j (by omega)
    (by rw [small]; omega) (by rw [small]; omega)
  rwa [small] at byte

end ProvableZdr.Gate.Proof.Receive
