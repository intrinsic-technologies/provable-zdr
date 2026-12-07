import ProvableZdr.Gate.Contracts.Cleanup.ScrubGuard
import ProvableZdr.Gate.Contracts.Launch.ClockLoads
import ProvableZdr.Gate.Proof.Successor
import LinuxUserProofs.Lift.Engine
import LinuxUserProofs.Step.StringModel

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Returns
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess
open X86Proofs.VM (Body)
open X86Proofs.Lift (OpOn)

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

/-- The address of an `exec` operation (empty for the other operations). -/
def opAddr {k : Nat} : OpOn KernelData k → List (BitVec 64)
  | .exec addr _ _ _ => [addr]
  | _ => []

/-- The guard of one operation at `pc`: the conjunct `Control.guards` asks of it. -/
def opGuard (pc : BitVec 64) (s : KernelState) {k : Nat} : OpOn KernelData k → Prop
  | .exec addr pre eff _ => pc = addr → X86Proofs.Lift.Guard Img.code pre eff s s.external
  | _ => True

/-- The `exec` addresses of a block, leaving out operation number `d` (if `some d`). -/
def execAddrsExcept : {n : Nat} → Option Nat → Body KernelData n → List (BitVec 64)
  | _, _, .terminate _ => []
  | _, none, .letOp op _ rest => opAddr op ++ execAddrsExcept none rest
  | _, some 0, .letOp _ _ rest => execAddrsExcept none rest
  | _, some (k + 1), .letOp op _ rest => opAddr op ++ execAddrsExcept (some k) rest

/-- The guard of operation number `d` of a block. -/
def guardAt (pc : BitVec 64) (s : KernelState) : {n : Nat} → Nat → Body KernelData n → Prop
  | _, _, .terminate _ => True
  | _, 0, .letOp op _ _ => opGuard pc s op
  | _, k + 1, .letOp _ _ rest => guardAt pc s k rest

theorem guards_letOp {pc : BitVec 64} {s : KernelState} {n arity : Nat} (op : OpOn KernelData arity)
    (operands : Vector (Fin n) arity) (rest : Body KernelData (n + 1)) :
    Control.guards pc s (.letOp op operands rest) ↔ opGuard pc s op ∧ Control.guards pc s rest := by
  cases op <;> exact Iff.rfl

theorem opGuard_of_not {pc : BitVec 64} {s : KernelState} {k : Nat} (op : OpOn KernelData k)
    (h : pc ∉ opAddr op) : opGuard pc s op := by
  cases op with
  | exec addr pre eff reads =>
    show pc = addr → _
    intro e
    exact (h (by rw [e]; exact List.mem_singleton_self addr)).elim
  | _ => trivial

/-- **The block's guards from one operation's guard.** -/
theorem guards_of_at {pc : BitVec 64} {s : KernelState} :
    ∀ {n : Nat} (d : Option Nat) (body : Body KernelData n),
      pc ∉ execAddrsExcept d body → (∀ k, d = some k → guardAt pc s k body) → Control.guards pc s body
  | _, _, .terminate _, _, _ => trivial
  | _, none, .letOp op operands rest, h, _ => by
    rw [execAddrsExcept, List.mem_append, not_or] at h
    exact (guards_letOp op operands rest).mpr
      ⟨opGuard_of_not op h.1, guards_of_at none rest h.2 (fun _ no => nomatch no)⟩
  | _, some 0, .letOp op operands rest, h, at0 => by
    rw [execAddrsExcept] at h
    have g := at0 0 rfl
    rw [guardAt] at g
    exact (guards_letOp op operands rest).mpr ⟨g, guards_of_at none rest h (fun _ no => nomatch no)⟩
  | _, some (k + 1), .letOp op operands rest, h, atK => by
    rw [execAddrsExcept, List.mem_append, not_or] at h
    refine (guards_letOp op operands rest).mpr ⟨opGuard_of_not op h.1, guards_of_at (some k) rest h.2 ?_⟩
    intro j eq
    have g := atK (j + 1) (by cases eq; rfl)
    rw [guardAt] at g
    exact g

/-- A list of components none of which is memory. -/
theorem noMem_of_all {cs : List Component} (h : (cs.all fun c => !c.isMem) = true) :
    ∀ c ∈ cs, ∀ x, ¬ c.Covers x := by
  intro c mem x cover
  have hc := List.all_eq_true.mp h c mem
  cases c with
  | mem addr len => simp [Component.isMem] at hc
  | _ => exact cover

/-- The guard of a register-only operation whose precondition is `RIP = pc`. -/
theorem regGuard {pc addr : BitVec 64} {s : KernelState} {eff : KernelState → X86Proofs.Effect}
    {reads : List X86Proofs.Lift.Reg}
    (atPC : s.RIP = pc) (noMem : ((eff s).components.all fun c => !c.isMem) = true) :
    opGuard pc s (OpOn.exec addr (fun t => t.RIP = addr) eff reads) := by
  show pc = addr → _
  intro e
  exact And.intro (atPC.trans e) (X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all noMem))

theorem writable_bss {h s} (layout : Control.ImageLayout h s) (priv : Control.PrivateWrites s.external)
    (active : Control.selected s) {a : BitVec 64} {len : Nat}
    (lo : 0x408000 ≤ a.toNat) (hi : a.toNat + len ≤ 0x554728) :
    LinuxUserProofs.Writable Img.code s.external a len := by
  have byte (j : Nat) (hj : j < len) : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have one (j : Nat) (hj : j < len) :=
    Cleanup.writable_gate_bss layout priv active (a := a + BitVec.ofNat 64 j)
      (by rw [byte j hj]; omega) (by rw [byte j hj]; omega)
  refine ⟨by unfold LinuxUserProofs.Memory.userLimit; omega, ?_, ?_⟩
  · intro j hj
    simpa [byte j hj] using (one j hj).2.1 0 (by decide)
  · intro x hx i hi j hj cell atCode atWord
    exact (one j hj).2.2 x hx i hi 0 (by decide) cell atCode (by simpa using atWord)

theorem loadGuard {pc addr A : BitVec 64} {w : Nat} {s : KernelState} {af : KernelState → BitVec 64}
    {eff : KernelState → X86Proofs.Effect} {reads : List X86Proofs.Lift.Reg}
    (atPC : s.RIP = pc) (hA : af s = A) (noMem : ((eff s).components.all fun c => !c.isMem) = true)
    (R : LinuxUserProofs.Readable s.external A w) :
    opGuard pc s (OpOn.exec addr (ForAllInputs (DataLoadPre addr af w)) eff reads) := by
  show pc = addr → _
  intro e
  subst e
  refine And.intro ((forAllInputs_dataLoadPre atPC).2 ?_)
    (X86Proofs.Lift.WriteGuard.writesOk_of_noMem _ _ _ (noMem_of_all noMem))
  rw [hA]
  exact R

/-- The guard of a store to a static address. -/
theorem storeGuard {pc addr A : BitVec 64} {w : Nat} {s : KernelState} {af : KernelState → BitVec 64}
    {eff : KernelState → X86Proofs.Effect} {reads : List X86Proofs.Lift.Reg}
    (atPC : s.RIP = pc) (hA : af s = A)
    (comps : ∃ B, (eff s).components.filter Component.isMem = [.mem B w] ∧ B = A)
    (W : LinuxUserProofs.Writable Img.code s.external A w) :
    opGuard pc s (OpOn.exec addr (ForAllInputs (DataStorePre addr af w)) eff reads) := by
  show pc = addr → _
  intro e
  subst e
  obtain ⟨B, cs, hB⟩ := comps
  subst hB
  refine And.intro ((forAllInputs_dataStorePre atPC).2 ?_) ((writesOk_store_iff cs).2 W.2.2)
  rw [hA]
  exact ⟨W.1, W.2.1⟩

theorem rsp_sib {s : KernelState} {R : BitVec 64} (hr : s.regValue .rsp = R) (d : Disp) (next : BitVec 64) :
    AddrMode.addr (.sib 4 none 0 d) s next = R + d.value :=
  congrArg (· + d.value) hr

theorem storeEffect_mem {p : BitVec 64} {len n : Nat} {addr : KernelState → BitVec 64}
    {v : KernelState → BitVec n} {s : KernelState} :
    (storeEffect p len addr v s).components.filter Component.isMem = [.mem (addr s) (n / 8)] := by
  rw [storeEffect_components]
  rfl

abbrev callerSP (pc : BitVec 64) : BitVec 64 := if pc = 0x4065a4 then 0x4479b0 else 0x4479d0

/-- The certified return restores the caller's stack pointer. The ELF layout gives the
six continuation instructions that touch this stack their load or store permission. -/
def Row (pc : BitVec 64) : Prop :=
  ∀ {h u stamp fault}, Control.ImageLayout h u → Control.PrivateWrites u.external → Control.selected u →
    u.RIP = pc → u.regValue .rsp = callerSP pc → ReadyToStepAt stamp fault u → Control.GateInstruction u

theorem row_of {pc : BitVec 64} {loc : Control.Location}
    (placed : Control.locate pc = some loc)
    (guard : ∀ {h u}, Control.ImageLayout h u → Control.PrivateWrites u.external → Control.selected u →
      ∀ t : KernelState, Control.GuardFrame t u → t.RIP = pc → t.regValue .rsp = callerSP pc →
      ∀ i : StepInputs, Control.guards pc (attemptState t i.bits) loc.body) : Row pc := by
  intro h u stamp fault image pages active ip sp ready
  refine ⟨⟨loc, ip ▸ placed, ?_⟩,fun _ => ready.readyMidRepAt.of_inputs,fun rep => Bool.noConfusion (ready.repeatClear.symm.trans rep)⟩
  intro t view i
  have atPc := view.rip.trans ip
  rw [atPc]
  exact guard image pages active t view atPc ((view.regValue .rsp).trans sp) i

theorem row_reg {pc : BitVec 64} {loc : Control.Location} (placed : Control.locate pc = some loc)
    (guard : ∀ s : KernelState, s.RIP = pc → Control.guards pc s loc.body) : Row pc :=
  row_of placed (fun _ _ _ t _ ip _ i => guard (attemptState t i.bits) ip)

theorem row_read {pc A : BitVec 64} {w : Nat} {loc : Control.Location}
    (placed : Control.locate pc = some loc) (lo : 0x408000 ≤ A.toNat) (hi : A.toNat+w ≤ 0x554728)
    (guard : ∀ s : KernelState, s.RIP = pc → s.regValue .rsp = callerSP pc →
      Readable s.external A w → Control.guards pc s loc.body) : Row pc := by
  apply row_of placed
  intro h u layout _ active t view ip sp i
  obtain ⟨task,found,_⟩ := (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.selected_task) active
  have read := (privconst% ProvableZdr.Gate.Contracts.Launch.ClockLoads ProvableZdr.Gate.Proof.bss_readable_of_task)
    layout active.1 task found A w lo hi
  exact guard (attemptState t i.bits) ip sp ((view.readable A w).2 (by simpa using read))

theorem row_store {pc : BitVec 64} {f : BitVec 64 → BitVec 64} {w : Nat} {loc : Control.Location}
    (placed : Control.locate pc = some loc) (lo : 0x408000 ≤ (f (callerSP pc)).toNat)
    (hi : (f (callerSP pc)).toNat+w ≤ 0x554728)
    (guard : ∀ (s : KernelState) (R : BitVec 64), s.RIP = pc → s.regValue .rsp = R →
      Writable Img.code s.external (f R) w → Control.guards pc s loc.body) : Row pc :=
  row_of placed (fun layout pages active t view ip sp i => guard (attemptState t i.bits) _ ip sp
    ((view.writable Img.code _ w).2 (writable_bss layout pages active lo hi)))

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Returns
