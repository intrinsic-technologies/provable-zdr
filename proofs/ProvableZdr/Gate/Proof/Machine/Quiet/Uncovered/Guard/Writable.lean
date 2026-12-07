import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Glue
import ProvableZdr.Gate.Contracts.Cleanup.ScrubGuard

/-! # Shared shapes for the residue modules: located guards, store windows, writable ranges

* `residue_at`, `residue_block`: a `ResidueGuard` from the located block of its PC.
* `objWithin`, `covers_within`: a census pointer-store object (`Census.Prov.ObjectBound`) at a
  constant or the phase frame bounds every byte the instruction may write (`WriteKind.MayWrite`).
* `window_of_bytes`: the bytes `A + j` (`j < w`) in `[lo, hi)` put `[A, A + w)` in `[lo, hi)`.
* `writable_segment`, `writable_arena`, `RunAfter.arenaWritable`: a range of a writable anonymous
  load segment (the gate BSS, a crypto arena) is `Writable` at a selected PID 1, and at every framed
  attempt state of an ordinary-run successor. The gate BSS itself is `(r.facts frame k).write`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Census CallSetup

/-! ## Located residue PCs -/

/-- A residue guard from the located block of its PC. -/
theorem residue_at {pc : Nat} {p : BitVec 64} (hp : p.toNat = pc) {loc : Control.Location}
    (found : Control.locate p = some loc)
    (guard : ∀ {h s w i u}, RunAfter h s w i u → u.RIP = p → ∀ t, Control.GuardFrame t u →
      ∀ j : StepInputs, Control.guards p (attemptState t j.bits) loc.body) : ResidueGuard pc := by
  intro h s w i u r at_
  have rip : u.RIP = p := BitVec.eq_of_toNat_eq (at_.trans hp.symm)
  exact ⟨loc, rip ▸ found, fun t frame j => by rw [frame.rip, rip]; exact guard r rip t frame j⟩

/-- Unfold a located block: every `exec` at another address is vacuous; at the residue PC rewrite
its address to the literal. -/
syntax "residue_block " ident : tactic
macro_rules
  | `(tactic| residue_block $b) => `(tactic| (
      simp only [$b:ident, Control.guards]
      repeat' (first | exact trivial | apply And.intro)
      all_goals intro e
      all_goals first | exact absurd e (by decide +kernel) | rw [← e]))

/-! ## Pointer-store objects -/

/-- A pointer-store object at a constant or the phase frame, inside `[lo, hi)`. -/
def objWithin (lo hi : Nat) (obj : Census.Prov.ObjectBound) : Bool :=
  match obj.start.base with
  | .constant c => decide ((lo : Int) ≤ (c : Int) + obj.start.offset ∧
      (c : Int) + obj.start.offset + obj.capacity ≤ hi)
  | .phase => decide ((lo : Int) ≤ (Control.phaseSP : Int) + obj.start.offset ∧
      (Control.phaseSP : Int) + obj.start.offset + obj.capacity ≤ hi)
  | .argument .. => false

theorem covers_within {obj : Census.Prov.ObjectBound} {wk : WriteCensus.WriteKind} {h : List Edge}
    {s : KernelState} {ctx} {lo hi : Nat}
    (cov : obj.Covers wk h s ctx) (ok : objWithin lo hi obj = true) :
    ∀ byte, wk.MayWrite (ctx.install s) byte → lo ≤ byte ∧ byte < hi := by
  obtain ⟨a, ⟨b, den, eq⟩, _, inside⟩ := cov
  intro byte may
  obtain ⟨l, r⟩ := inside byte may
  rcases obj with ⟨⟨base, off⟩, cap⟩
  cases base with
  | constant c =>
    simp only [objWithin, decide_eq_true_eq] at ok
    change b = c at den
    subst den
    dsimp only at *
    omega
  | phase =>
    simp only [objWithin, decide_eq_true_eq] at ok
    change b = Control.phaseSP at den
    subst den
    dsimp only at *
    omega
  | argument => simp [objWithin] at ok

/-- The bytes `A + j` (`j < w`) in `[lo, hi)`, with `w ≤ lo`: `[A, A + w)` is in `[lo, hi)`. -/
theorem window_of_bytes {A : BitVec 64} {w lo hi : Nat} (hw : 0 < w) (hlo : w ≤ lo)
    (bytes : ∀ j < w, lo ≤ (A + BitVec.ofNat 64 j).toNat ∧ (A + BitVec.ofNat 64 j).toNat < hi) :
    lo ≤ A.toNat ∧ A.toNat + w ≤ hi := by
  have f0 := bytes 0 hw
  have w64 : w < 2^64 := by have := (A + BitVec.ofNat 64 0).isLt; omega
  have at_ (j : Nat) (hj : j < w) : (A + BitVec.ofNat 64 j).toNat = (A.toNat + j) % 2^64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  have fl := bytes (w - 1) (by omega)
  rw [at_ 0 hw] at f0
  rw [at_ (w - 1) (by omega)] at fl
  have := A.isLt
  omega

/-! ## Writable ranges at the successor -/

theorem writable_of_bytes {s : KernelState} {a : BitVec 64} {len : Nat}
    (bound : a.toNat + len ≤ 2^47)
    (one : ∀ j < len, Writable Img.code s.external (a + BitVec.ofNat 64 j) 1) :
    Writable Img.code s.external a len := by
  have byte (j : Nat) (hj : j < len) : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold LinuxUserProofs.Memory.userLimit; omega, ?_, ?_⟩
  · intro j hj
    simpa [byte j hj] using (one j hj).2.1 0 (by decide)
  · intro x hx i hi j hj cell atCode atWord
    exact (one j hj).2.2 x hx i hi 0 (by decide) cell atCode (by simpa using atWord)

/-- A byte of a writable anonymous load segment (as `Cleanup.writable_gate_bss`). -/
theorem writable_segment_byte {h s} (layout : Control.ImageLayout h s)
    (priv : Control.PrivateWrites s.external) (active : Control.selected s)
    {seg : Loader.LoadSegment} (segIn : seg ∈ Qemu.image.loads)
    (rw : seg.permissions.write = true) (top : seg.vaddr + seg.memsz ≤ 2^47)
    {a : BitVec 64} (lo : seg.vaddr ≤ a.toNat) (hi : a.toNat < seg.vaddr + seg.memsz) :
    Writable Img.code s.external a 1 := by
  let text : Loader.LoadSegment := ⟨5,0x23000,0x400000,0x698f,0x698f,4096⟩
  have textIn : text ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨arg,cfg,choice,sp,_,vm,_,segs⟩ := layout.source
  have offset : a.toNat - seg.vaddr < seg.memsz := by omega
  have addr : seg.vaddr + (a.toNat - seg.vaddr) = a.toNat := by omega
  obtain ⟨cur,m,p,found,atDst,back,perm,_,_⟩ := layout.segment segIn offset
  cases Option.some.inj (found.symm.trans vm)
  rw [addr] at atDst
  have writable : m.permissions.write = true := by rw [perm]; exact rw
  have anon := priv.anonymous _ vm _ _ atDst writable
  have page : m.pagePermissions.write = true := by
    simp [AddressSpace.Mapping.pagePermissions,back,anon,writable]
  have selected : LinuxUserProofs.Memory.space s.external = sp := by
    obtain ⟨t,tidget⟩ : ∃ t, s.external.task? pid1 = some t := by
      cases e : s.external.task? pid1 with
      | none =>
        have live := active.2
        rw [e] at live
        exact (Bool.noConfusion live)
      | some t => exact ⟨_,rfl⟩
    simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,
      active.1,tidget,layout.taskSpace _ tidget,vm]
  refine ⟨?_,?_,?_⟩
  · change a.toNat + 1 ≤ 2^47; omega
  · intro j bound
    obtain rfl : j = 0 := by omega
    exact ⟨m,by simpa [selected] using atDst,page⟩
  · intro x member i iBound j jBound cell atCode atStore
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rw [selected, show x.1 + BitVec.ofNat 64 0 = x.1 from BitVec.add_zero _] at atCode
    rw [selected, show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at atStore
    obtain ⟨off,bound,ip,_⟩ := Cleanup.gate_text_byte member
    obtain ⟨other,v,q,vs,atIp,vback,vperm,_,_⟩ := layout.segment textIn (show off < text.memsz from bound)
    cases Option.some.inj (vs.symm.trans vm)
    have textAddr : text.vaddr + off = x.1.toNat := ip.symm
    rw [textAddr] at atIp
    have left := (segs seg segIn _ offset).1
    have right := (segs text textIn _ bound).1
    rw [addr] at left
    rw [textAddr] at right
    have ro : v.permissions.write = false := by rw [vperm]; decide
    have apart := Cleanup.loaded_pages_separate (left.symm.trans atDst) (right.symm.trans atIp) back
      vback writable ro
    rw [LinuxUserProofs.Memory.location_of_mapping _ _ _ _ atIp vback] at atCode
    rw [LinuxUserProofs.Memory.location_of_mapping _ _ _ _ atDst back] at atStore
    exact apart (congrArg Prod.fst (Option.some.inj (atStore.trans atCode.symm)))

/-- A range of a writable anonymous load segment. -/
theorem writable_segment {h s} (layout : Control.ImageLayout h s)
    (priv : Control.PrivateWrites s.external) (active : Control.selected s)
    {seg : Loader.LoadSegment} (segIn : seg ∈ Qemu.image.loads)
    (rw : seg.permissions.write = true) (top : seg.vaddr + seg.memsz ≤ 2^47)
    {a : BitVec 64} {len : Nat} (lo : seg.vaddr ≤ a.toNat) (hi : a.toNat + len ≤ seg.vaddr + seg.memsz) :
    Writable Img.code s.external a len := by
  apply writable_of_bytes (by omega)
  intro j hj
  have exact : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact writable_segment_byte layout priv active segIn rw top (by rw [exact]; omega)
    (by rw [exact]; omega)

/-- The crypto arenas (`CryptoBridge.Footprint`). -/
def arenas : List (Nat × Nat) := [(0x300000, 0x11000), (0x22000000, 0x1000), (0x32000000, 0x1000)]

/-- A crypto arena is writable at a selected PID 1. -/
theorem writable_arena {h s} (layout : Control.ImageLayout h s)
    (priv : Control.PrivateWrites s.external) (active : Control.selected s)
    {base size : Nat} (arena : (base, size) ∈ arenas)
    {a : BitVec 64} {len : Nat} (lo : base ≤ a.toNat) (hi : a.toNat + len ≤ base + size) :
    Writable Img.code s.external a len := by
  simp only [arenas, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at arena
  rcases arena with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact writable_segment (seg := ⟨6, 0, 0x300000, 0, 0x11000, 4096⟩) layout priv active
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) (by decide)
      lo hi
  · exact writable_segment (seg := ⟨6, 0, 0x22000000, 0, 0x1000, 4096⟩) layout priv active
      (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by decide)
      (by decide) lo hi
  · exact writable_segment (seg := ⟨6, 0, 0x32000000, 0, 0x1000, 4096⟩) layout priv active
      (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem) (by decide)
      (by decide) lo hi
namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- A crypto arena is writable at every framed attempt state of the successor. -/
theorem arenaWritable (r : RunAfter h s w i u) {t : KernelState} (frame : Control.GuardFrame t u)
    (k : StepInputs) {base size : Nat} (arena : (base, size) ∈ arenas)
    {a : BitVec 64} {len : Nat} (lo : base ≤ a.toNat) (hi : a.toNat + len ≤ base + size) :
    Writable Img.code (attemptState t k.bits).external a len := by
  obtain ⟨layout, anon⟩ := parent_run_layout r.inv r.src r.target r.on.1 r.step
  obtain ⟨pages, disjoint⟩ := return_pages r.inv r.src r.target r.step
  have priv : Control.PrivateWrites u.external :=
    ⟨anon, fun sp row a m pb mapped _ back => disjoint sp row a m pb mapped back⟩
  exact (frame.writable Img.code a len).2 (writable_arena layout priv r.after arena lo hi)

end RunAfter

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
