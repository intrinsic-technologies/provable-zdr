import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractUpdateRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractFinalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.StackCall
import Hkdf.Proofs.Standard.Traced.Update.WithLoop

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The three addresses reached with only the shift's ZF agreed on. -/
abbrev weakPC (pc : BitVec 64) : Prop := pc = 0x200016c2 ∨ pc = 0x200016da ∨ pc = 0x20001722

/-- A raw state of the input loop on the paired run. Every flag except AF agrees,
or the state follows a block-count shift and only ZF does. -/
def OnRun {e : Edge} {initial} (v : EntryView e.after initial) (t : RamState) : Prop :=
  ∃ tick, Advances (returnBoundary initial) tick initial t ∧
    (PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        tick GuardOp.live ∨
      (weakPC t.RIP ∧ PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after tick Loop.shiftFlag))

theorem Covered.onRun {e : Edge} {initial tick t} {v : EntryView e.after initial} (cov : Covered v tick t) : OnRun v t :=
  ⟨tick,cov.1,.inl cov.2⟩

theorem OnRun.full {e : Edge} {initial t pc} {v : EntryView e.after initial} (sel : OnRun v t) (ip : t.RIP = pc)
    (strong : ¬ weakPC pc) : ∃ tick, Covered v tick t := by
  obtain ⟨tick,path,full | ⟨weak,_⟩⟩ := sel
  · exact ⟨tick,path,full⟩
  · exact (strong (ip ▸ weak)).elim

theorem OnRun.weak {e : Edge} {initial t} {v : EntryView e.after initial} (sel : OnRun v t) :
    ∃ tick, Advances (returnBoundary initial) tick initial t ∧ PairedPrefix HkdfBody.table (callFrame .extract e)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick Loop.shiftFlag := by
  obtain ⟨tick,path,full | ⟨_,weak⟩⟩ := sel
  · exact ⟨tick,path,weakenPrefix full (fun f hf eq => by subst eq; exact hf)⟩
  · exact ⟨tick,path,weak⟩

theorem OnRun.ofFull {e : Edge} {initial t tick paired} {v : EntryView e.after initial}
    (path : Advances (returnBoundary initial) tick initial t)
    (prefix_ : PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after paired GuardOp.live) (same : paired = tick := by omega) : OnRun v t :=
  ⟨tick,path,.inl (same ▸ prefix_)⟩

theorem OnRun.ofWeak {e : Edge} {initial t tick paired} {v : EntryView e.after initial}
    (path : Advances (returnBoundary initial) tick initial t) (land : weakPC t.RIP)
    (prefix_ : PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after paired Loop.shiftFlag) (same : paired = tick := by omega) : OnRun v t :=
  ⟨tick,path,.inr ⟨land,same ▸ prefix_⟩⟩

/-- What the descriptor loads keep of the state at the head of an iteration. -/
structure Tracked (a r : RamState) : Prop where
  index : r.regValue .r14 = a.regValue .r14
  memory : r.external = a.external

theorem Tracked.next {a r t : RamState} {x : ScalarLoad} (old : Tracked a r) (held : (x.effect r).Holds r t)
    (other : x.dst ≠ 14) : Tracked a t := by
  have comps : (x.effect r).components = [.reg x.dst, .rip] := rfl
  refine ⟨(held.agrees.read (n := 64) (r := 14) ?_).trans old.index,(held.agrees.external ?_).trans old.memory⟩
  · rw [comps]
    intro mem
    rcases List.mem_cons.mp mem with same | rest
    · exact other (Component.reg.inj same).symm
    · cases List.mem_singleton.mp rest
  · rw [comps]
    intro c mem addr hit
    rcases List.mem_cons.mp mem with rfl | rest
    · exact hit
    · cases List.mem_singleton.mp rest
      exact hit

theorem loadValue {x : ScalarLoad} {r t : RamState} (held : (x.effect r).Holds r t) :
    (Operand.reg x.dst : Operand 64).read t = (memLoad r.external (x.addr r) x.bits).setWidth 64 := held.writes

local macro "kp" : term => `(⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)

section
variable {e : Edge} {h ret state initial args f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include facts src

private abbrev Reach (tick : Nat) (r p : RamState) (k : KernelState) :=
  KeyReach HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k

theorem stackOperand {tick r p k off bytes} (here : Reach v tick r p k) (below : off ≤ Wrapper.extract.stackBudget)
    (above : bytes ≤ off+8) : MemReadable r (stackPtr initial - BitVec.ofNat 64 off) bytes ∧
      ∀ j < bytes, v.watch (stackPtr initial - BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  obtain ⟨_,wrapper⟩ := facts.valid
  have mem := P256.Proofs.Program.stack_sub_readable wrapper.stack below above
  exact ⟨P256.Proofs.Program.readable_of_grow mem (fun a => (here.backed a).1),
    fun j hj => stackWatched v facts src below above hj⟩

theorem slotOperand {tick r p k} (x : ScalarLoad) (here : Reach v tick r p k)
    (sp : stackPtr r = stackPtr initial - BitVec.ofNat 64 520) {disp off : Nat}
    (address : x.addr r = stackPtr r + BitVec.ofNat 64 disp) (slot : 520 = off+disp) (above : x.bits/8 ≤ off+8) :
    MemReadable r (x.addr r) (x.bits/8) ∧ ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j) := by
  have target : x.addr r = stackPtr initial - BitVec.ofNat 64 off := by
    rw [address,sp,slot,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [target]
  exact stackOperand v facts src here (by change off ≤ 1792; omega) above

/-- A watched load which also carries an observation of the raw state to the next tick. -/
theorem AtL.loadWith {tick} (x : ScalarLoad) (row : x.Registered HkdfBody.table) {P Q : RamState → Prop}
    (base : AtL v tick x.pc GuardOp.live) (kept : RegisterEffect.PreservesStack HkdfBody.table x.pc)
    (inv : ∀ {r p k}, Reach v tick r p k → P r)
    (operand : ∀ {r p k}, Reach v tick r p k → P r → stackPtr r = stackPtr initial - BitVec.ofNat 64 520 →
      MemReadable r (x.addr r) (x.bits/8) ∧ ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j))
    (next : ∀ {r t : RamState}, P r → stackPtr r = stackPtr initial - BitVec.ofNat 64 520 → (x.effect r).Holds r t → Q t) :
    AtL v (tick+1) (x.pc+BitVec.ofNat 64 x.length) GuardOp.live ∧ ∀ {r p k}, Reach v (tick+1) r p k → Q r := by
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick x.pc GuardOp.live := ⟨base.paired,fun here => (base.position here).1⟩
  have step {r p k} (here : Reach v tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned HkdfBody.table (returnBoundary initial) v.watch (callFrame .extract e) r p k i t q u ∧
        (KeyReady GuardOp.live t q u ∧ t.RIP = x.pc+BitVec.ofNat 64 x.length) ∧ Q t := by
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have ready := base.paired.2 here
    obtain ⟨rip,sp⟩ := base.position here
    obtain ⟨read,watch⟩ := operand here (inv here) sp
    obtain ⟨t,q,u,owned,rt,rq,ru,flags,shadow,held⟩ := ScalarLoad.reached (w := .extract) (by decide) v facts.reached
      facts.endpoint facts.call facts.machine facts.valid facts.footprint src here row (cur.fullCPU.rip.symm.trans rip)
      read watch ready.flags ready.shadowFlags ready.ram ready.shadow ready.kernel i
    exact ⟨t,q,u,owned,⟨⟨rt,rq,ru,flags,shadow⟩,held.rip⟩,next (inv here) sp held⟩
  refine ⟨RegisterEffect.AtPC.withStack src base (atPC.advance src (fun here i => ?_)) kept,fun here => ?_⟩
  · obtain ⟨t,q,u,owned,rd,_⟩ := step here i
    exact ⟨t,q,u,owned,rd.1,rd.2⟩
  · exact here.afterOne src (fun r _ _ => Q r) (fun _ old => old) (fun prev i => by
      obtain ⟨t,q,u,owned,_,qt⟩ := step prev i
      exact ⟨t,q,u,owned,qt⟩)

theorem dispatchHook {a u salt} (sel : OnRun v a) (st : Standard.Initialized initial a salt)
    (steps : Advances (returnBoundary initial) 2 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full st.rip (by decide)
  have f1 : AtL v (t0+1) 0x20001607 GuardOp.live :=
    LoopCompare.dispatch.atDepth v facts src (cov.atFrame st.rip st.rsp)
  exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f1 Loop.b1607)

theorem enterHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x2000160d)
    (steps : Advances (returnBoundary initial) 3 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x2000160d GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r160d (after := GuardOp.live) (fun _ h => h) kp
  have f2 := AtL.reg v facts src f1 Loop.r1610 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f2 Loop.b1617)

theorem loadHook {inputs : Array Hkdf.Spec.Program.Input} (watched : InputsWatched v inputs) {a u salt index}
    (sel : OnRun v a) (st : Standard.LoopState initial a salt inputs index)
    (pointer : MemReadable a (initial.regValue .rdi + BitVec.ofNat 64 (8 * index)) 8)
    (length : MemReadable a (initial.regValue .rdx + BitVec.ofNat 64 (8 * index)) 8)
    (steps : Advances (returnBoundary initial) 5 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full st.rip (by decide)
  let i : Fin inputs.size := ⟨index,st.remaining⟩
  have shift {r : RamState} (same : r.regValue .r14 = a.regValue .r14) :
      r.regValue .r14 <<< (3 : Nat) = BitVec.ofNat 64 (8 * index) := by
    rw [same,st.indexRegister,BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 index * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul,Nat.mul_comm]
  have f0 : AtL v t0 0x20001649 GuardOp.live := cov.atFrame st.rip st.rsp
  have inv0 : ∀ {r p k}, Reach v t0 r p k → Tracked a r := by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans cov.1)
    exact ⟨rfl,rfl⟩
  obtain ⟨f1,inv1⟩ := AtL.loadWith v facts src Loop.l1649 Loop.l1649Row
    (Q := fun t => Tracked a t ∧ t.regValue .rax = initial.regValue .rdi) f0 kp inv0
    (fun here _ sp => slotOperand v facts src Loop.l1649 here sp (disp := 104) (off := 416) rfl rfl (by decide))
    (fun {r t} old sp held => ⟨old.next held (by decide),by
      have value := loadValue held
      change t.regValue .rax = (memLoad r.external (stackPtr r + 104) 64).setWidth 64 at value
      rw [value,BitVec.setWidth_eq,old.memory,sp]
      exact st.pointerTable⟩)
  obtain ⟨f2,inv2⟩ := AtL.loadWith v facts src Loop.l164e Loop.l164eRow (Q := fun t => Tracked a t) f1 kp inv1
    (fun {r _ _} here old _ => by
      have target : Loop.l164e.addr r = initial.regValue .rdi + BitVec.ofNat 64 (8 * index) := by
        change r.regValue .rax + (r.regValue .r14 <<< (3 : Nat)) + 0#64 = _
        rw [BitVec.add_zero,old.2,shift old.1.index]
      rw [target]
      exact ⟨P256.Proofs.Program.readable_of_grow pointer (fun addr present => old.1.memory ▸ present),
        fun j hj => (watched i).1 j hj⟩)
    (fun old _ held => old.1.next held (by decide))
  obtain ⟨f3,inv3⟩ := AtL.loadWith v facts src Loop.l1652 Loop.l1652Row
    (Q := fun t => Tracked a t ∧ t.regValue .rax = initial.regValue .rdx) f2 kp inv2
    (fun here _ sp => slotOperand v facts src Loop.l1652 here sp (disp := 112) (off := 408) rfl rfl (by decide))
    (fun {r t} old sp held => ⟨old.next held (by decide),by
      have value := loadValue held
      change t.regValue .rax = (memLoad r.external (stackPtr r + 112) 64).setWidth 64 at value
      rw [value,BitVec.setWidth_eq,old.memory,sp]
      exact st.lengthTable⟩)
  obtain ⟨f4,_⟩ := AtL.loadWith v facts src Loop.l1657 Loop.l1657Row (Q := fun _ => True) f3 kp inv3
    (fun {r _ _} here old _ => by
      have target : Loop.l1657.addr r = initial.regValue .rdx + BitVec.ofNat 64 (8 * index) := by
        change r.regValue .rax + (r.regValue .r14 <<< (3 : Nat)) + 0#64 = _
        rw [BitVec.add_zero,old.2,shift old.1.index]
      rw [target]
      exact ⟨P256.Proofs.Program.readable_of_grow length (fun addr present => old.1.memory ▸ present),
        fun j hj => (watched i).2.1 j hj⟩)
    (fun _ _ _ => trivial)
  have f5 := AtFrame.load v facts src Loop.l165b f4 Loop.l165bRow (disp := 183) (offset := 337) (fun _ => rfl) rfl
    (by decide) (by decide)
  exact OnRun.ofFull (cov.1.trans steps) f5.paired

theorem prepareHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x20001664)
    (steps : Advances (returnBoundary initial) 5 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x20001664 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r1664 (after := GuardOp.live) (fun _ h => h) kp
  have f2 := AtL.reg v facts src f1 Loop.r1669 (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r166c (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r166f (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f4 Loop.b1672)

theorem shortSetupHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x20001620)
    (steps : Advances (returnBoundary initial) 4 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x20001620 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r1620 (after := GuardOp.live) (fun _ h => h) kp
  have f2 := AtL.reg v facts src f1 Loop.r1624 (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r1628 (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r162b (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f4.paired

omit src in
theorem copyHook {inputs : Array Hkdf.Spec.Program.Input} (watched : InputsWatched v inputs)
    {site : Standard.Update.Short.CopySite} {a c : RamState} {count : Nat} {i : Fin inputs.size}
    {sourceOffset position : Nat} (sel : OnRun v a) (ip : a.RIP = site.pc) (target : a.regValue .r12 = 0x2000dd60)
    (write : MemWritable a (pushAddr a) 8) (push : pushAddr a = stackPtr initial - 528)
    (one : Advances (returnBoundary initial) 1 a c) (spC : stackPtr c = stackPtr initial - 528)
    (pre : CalleePre c (returnBoundary initial) 0x2000dd60 count count 0)
    (len : c.regValue .rdx = BitVec.ofNat 64 count) (low : count < 2^32)
    (srcC : c.regValue .rsi = inputs[i].address + BitVec.ofNat 64 sourceOffset)
    (srcBound : sourceOffset + count ≤ inputs[i].bytes.size)
    (dstC : c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 (400 - position)) (dstBound : position + count ≤ 64) :
    ∃ t, OnRun v t ∧ CalleeResult c t (returnBoundary initial) count 0 ∧
      (∀ j < count, t.external[c.regValue .rdi + BitVec.ofNat 64 j]? = c.external[c.regValue .rsi + BitVec.ofNat 64 j]?) ∧
      AgreesExcept (Common.Memory.Copy.copyComponents c count ++ [.reg 4, .rip]) c t := by
  have call : ∃ back, RegisterCall.Registered site.pc back 12 ∧ ¬ weakPC site.pc := by
    cases site
    · exact ⟨_,Loop.call162e,by decide⟩
    · exact ⟨_,Loop.call168c,by decide⟩
    · exact ⟨_,Loop.call1703,by decide⟩
  obtain ⟨back,row,strong⟩ := call
  obtain ⟨t0,cov⟩ := sel.full ip strong
  obtain ⟨t,covT,result,bytes,frame⟩ := memcpyCall v facts cov row ip target write one (depth := 520) push spC
    (by decide) pre len low
    (by
      intro j hj
      rw [show rsi.read c = c.regValue .rsi from rfl,srcC,BitVec.add_assoc,← BitVec.ofNat_add]
      exact (watched i).2.2 (sourceOffset+j) (by omega))
    (by
      intro addr hit
      rw [show rdi.read c = c.regValue .rdi from rfl,dstC] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract facts.valid) (offset := 400-position)
        (bytes := count) (by change 400-position ≤ 1792; omega) (by omega) hit)
  exact ⟨t,⟨_,covT.1,.inl covT.2⟩,result,bytes,frame⟩

theorem shortFinishHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x20001631)
    (steps : Advances (returnBoundary initial) 2 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x20001631 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r1631 (after := GuardOp.live) (fun _ h => h) kp
  have f2 := AtFrame.storeByte v facts src Loop.s1634 f1 Loop.s1634Row (disp := 183) (offset := 337) (fun _ => rfl) rfl
    rfl rfl kp
  exact OnRun.ofFull (cov.1.trans steps) f2.paired

theorem finishHook {a u} {short : Bool} (sel : OnRun v a) (pres : Standard.Preserved initial a)
    (ip : a.RIP = Standard.Update.finishPC short) (steps : Advances (returnBoundary initial) 3 a u) : OnRun v u := by
  cases short
  · have ip' : a.RIP = 0x20001706 := ip
    obtain ⟨t0,cov⟩ := sel.full ip' (by decide)
    have f0 : AtL v t0 0x20001706 GuardOp.live := cov.atFrame ip' pres.rsp
    have f1 : AtL v (t0+1) 0x20001709 GuardOp.live := AtL.incIndex v facts src inc1706 kp f0
    have f2 : AtL v (t0+1+1) 0x2000170e GuardOp.live := LoopCompare.finishLong.atDepth v facts src f1
    exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f2 Loop.b170e)
  · have ip' : a.RIP = 0x2000163b := ip
    obtain ⟨t0,cov⟩ := sel.full ip' (by decide)
    have f0 : AtL v t0 0x2000163b GuardOp.live := cov.atFrame ip' pres.rsp
    have f1 : AtL v (t0+1) 0x2000163e GuardOp.live := AtL.incIndex v facts src inc163b kp f0
    have f2 : AtL v (t0+1+1) 0x20001643 GuardOp.live := LoopCompare.finishShort.atDepth v facts src f1
    exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f2 Loop.b1643)

theorem jumpHook {a u} (sel : OnRun v a) (sp : stackPtr a = Standard.frameBase initial)
    (ip : a.RIP = 0x20001714 ∨ a.RIP = 0x20001722) (steps : Advances (returnBoundary initial) 1 a u)
    (land : a.RIP = 0x20001722 → u.RIP = 0x200016da) : OnRun v u := by
  rcases ip with ip | ip
  · obtain ⟨t0,cov⟩ := sel.full ip (by decide)
    have f0 : AtL v t0 0x20001714 GuardOp.live := cov.atFrame ip sp
    exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f0 Loop.b1714)
  · obtain ⟨t0,path,paired⟩ := sel.weak
    have f0 : AtL v t0 0x20001722 Loop.shiftFlag := locate path paired ip sp
    exact OnRun.ofWeak (path.trans steps) (.inr (.inl (land ip)))
      (AtL.branch v facts src f0 Loop.b1722 (fun _ mem => (List.not_mem_nil mem).elim))

theorem tailDispatchHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x20001674)
    (steps : Advances (returnBoundary initial) 2 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x20001674 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r1674 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) (AtL.jump v facts src f1 Loop.b1677)

theorem movedHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x20001716)
    (steps : Advances (returnBoundary initial) 1 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x20001716 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r1716 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f1.paired

theorem fillSetupHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x2000167d)
    (steps : Advances (returnBoundary initial) 4 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x2000167d GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r167d (after := GuardOp.live) (fun _ h => h) kp
  have f2 := AtL.reg v facts src f1 Loop.r1681 (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r1685 (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r1689 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f4.paired

theorem fillCountHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x2000168f)
    (steps : Advances (returnBoundary initial) 4 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x2000168f GuardOp.live := cov.atFrame ip pres.rsp
  have f1 : AtL v (t0+1) 0x20001697 GuardOp.live := counterStep false 0x2000168f Loop.c168fRow v facts src kp
    (fun _ carry => by cases carry) f0
  have f2 := AtL.reg v facts src f1 Loop.r1697 (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r169c (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r16a4 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f4.paired

theorem compressBufferHook {a c : RamState} {hash : Array UInt32} {bytes : ByteArray} (sel : OnRun v a)
    (ip : a.RIP = 0x200016a9) (write : MemWritable a (pushAddr a) 8) (push : pushAddr a = stackPtr initial - 528)
    (one : Advances (returnBoundary initial) 1 a c) (spC : stackPtr c = stackPtr initial - 528)
    (dst : c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336)
    (inp : c.regValue .rsi = stackPtr initial - BitVec.ofNat 64 400)
    (sha : CompressionPre c (returnBoundary initial) hash bytes 1) :
    ∃ t, OnRun v t ∧ CompressionResult c t (returnBoundary initial) hash bytes := by
  obtain ⟨_,wrap⟩ := facts.valid
  have avoid := (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  obtain ⟨t,elapsed,result,returned⟩ := Compression.stackCall (w := .extract) (by decide) rfl v facts.reached
    facts.endpoint facts.call facts.machine facts.valid facts.footprint src cov.1 one write
    (depth := 520) push spC (hashOff := 336) dst (inputOff := 400) inp (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun a h page => avoid a h (.inr page)) sha Loop.sha16a9 (cov.atPC ip)
  exact ⟨t,⟨_,cov.1.trans elapsed,.inl returned.paired⟩,result⟩

theorem filledHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x200016ae)
    (steps : Advances (returnBoundary initial) 2 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x200016ae GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtFrame.storeByte v facts src Loop.s16ae f0 Loop.s16aeRow (disp := 183) (offset := 337) (fun _ => rfl) rfl
    rfl rfl kp
  have f2 := AtL.reg v facts src f1 Loop.r16b6 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f2.paired

theorem selectHook {a u} {empty : Bool} (sel : OnRun v a) (sp : stackPtr a = Standard.frameBase initial)
    (ip : a.RIP = (if empty then 0x20001719 else 0x200016b9)) (steps : Advances (returnBoundary initial) 3 a u)
    (land : weakPC u.RIP) : OnRun v u := by
  cases empty
  · have ip' : a.RIP = 0x200016b9 := ip
    obtain ⟨t0,cov⟩ := sel.full ip' (by decide)
    have f0 : AtL v t0 0x200016b9 GuardOp.live := cov.atFrame ip' sp
    have f1 := AtL.reg v facts src f0 Loop.r16b9 (after := GuardOp.live) (fun _ h => h) kp
    have f2 := AtL.reg v facts src f1 Loop.r16bc (after := Loop.shiftFlag) (fun _ h => h) kp
    exact OnRun.ofWeak (cov.1.trans steps) land (AtL.branch v facts src f2 Loop.b16c0 (by
      intro flag mem
      obtain rfl : flag = .ZF := List.mem_singleton.mp mem
      trivial))
  · have ip' : a.RIP = 0x20001719 := ip
    obtain ⟨t0,cov⟩ := sel.full ip' (by decide)
    have f0 : AtL v t0 0x20001719 GuardOp.live := cov.atFrame ip' sp
    have f1 := AtL.reg v facts src f0 Loop.r1719 (after := GuardOp.live) (fun _ h => h) kp
    have f2 := AtL.reg v facts src f1 Loop.r171c (after := Loop.shiftFlag) (fun _ h => h) kp
    exact OnRun.ofWeak (cov.1.trans steps) land (AtL.branch v facts src f2 Loop.b1720 (by
      intro flag mem
      obtain rfl : flag = .ZF := List.mem_singleton.mp mem
      trivial))

theorem bulkSetupHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x200016c2)
    (steps : Advances (returnBoundary initial) 3 a u) : OnRun v u := by
  obtain ⟨t0,path,paired⟩ := sel.weak
  have f0 : AtL v t0 0x200016c2 Loop.shiftFlag := locate path paired ip pres.rsp
  have f1 : AtL v (t0+1) 0x200016ca GuardOp.live := counterStep true 0x200016c2 Loop.c16c2Row v facts src kp
    (fun contra => nomatch contra) f0
  have f2 := AtL.reg v facts src f1 Loop.r16ca (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r16d2 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (path.trans steps) f3.paired

theorem compressInputHook {inputs : Array Hkdf.Spec.Program.Input} (watched : InputsWatched v inputs)
    {a c : RamState} {hash : Array UInt32} {i : Fin inputs.size} {offset count : Nat} (sel : OnRun v a)
    (ip : a.RIP = 0x200016d5) (write : MemWritable a (pushAddr a) 8) (push : pushAddr a = stackPtr initial - 528)
    (one : Advances (returnBoundary initial) 1 a c) (spC : stackPtr c = stackPtr initial - 528)
    (dst : c.regValue .rdi = stackPtr initial - BitVec.ofNat 64 336)
    (inp : c.regValue .rsi = inputs[i].address + BitVec.ofNat 64 offset)
    (bound : offset + 64 * count ≤ inputs[i].bytes.size) (pos : 0 < count)
    (sha : CompressionPre c (returnBoundary initial) hash (inputs[i].bytes.extract offset (offset + 64 * count)) count) :
    ∃ t, OnRun v t ∧ CompressionResult c t (returnBoundary initial) hash
      (inputs[i].bytes.extract offset (offset + 64 * count)) := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have start : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (t0+1) 0x200095c0 GuardOp.live := by
    apply RegisterEffect.AtPC.advance src (cov.atPC ip)
    intro r p k here inputs'
    cases Option.some.inj (here.rawAdvances.1.symm.trans cov.1)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,rd,held,_⟩ := StackPush.reached (w := .extract) (by decide) v facts.reached facts.endpoint
      facts.call facts.machine facts.valid facts.footprint src here Loop.sha16d5 (cur.fullCPU.rip.symm.trans ip)
      (cov.2.2 here) ⟨write.low,write.mem,write.tables⟩ (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack
        (offset := 528) (bytes := 8) (by decide) (by decide) (push ▸ hit)) inputs'
    exact ⟨t,q,u,owned,rd,held.rip⟩
  have path := cov.1.trans one
  obtain ⟨t,run,result,paired⟩ := Compression.physicalInvocation (w := .extract) (by decide) rfl v facts.reached
    facts.endpoint facts.call facts.machine facts.valid facts.footprint src (depth := 520) sha pos path spC
    (fun a h page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a h (.inr page)) (by decide) (by decide)
    (fun _ hit => .inr (.inl (stackInside v facts.call wrap.stack (depth := 528) (by decide) spC hit)))
    (by
      rw [dst]
      exact fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack (offset := 336) (bytes := 32) (by decide)
        (by decide) hit)
    (by
      rw [inp]
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact (watched i).2.2 (offset+j) (by omega))
    start
  exact ⟨t,⟨_,path.trans run,.inl paired.paired⟩,result⟩

theorem tailRegistersHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x200016da)
    (steps : Advances (returnBoundary initial) 5 a u) : OnRun v u := by
  obtain ⟨t0,path,paired⟩ := sel.weak
  have f0 : AtL v t0 0x200016da Loop.shiftFlag := locate path paired ip pres.rsp
  have f1 := AtL.reg v facts src f0 Loop.r16da (after := Loop.shiftFlag) (fun _ h => h) kp
  have f2 := AtL.reg v facts src f1 Loop.r16dd (after := Loop.shiftFlag) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r16e7 (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r16ea (after := GuardOp.live) (fun _ h => h) kp
  have f5 := AtL.reg v facts src f4 Loop.r16ed (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (path.trans steps) f5.paired

theorem tailSetupHook {a u} (sel : OnRun v a) (pres : Standard.Preserved initial a) (ip : a.RIP = 0x200016f0)
    (steps : Advances (returnBoundary initial) 4 a u) : OnRun v u := by
  obtain ⟨t0,cov⟩ := sel.full ip (by decide)
  have f0 : AtL v t0 0x200016f0 GuardOp.live := cov.atFrame ip pres.rsp
  have f1 := AtFrame.storeByte v facts src Loop.s16f0 f0 Loop.s16f0Row (disp := 183) (offset := 337) (fun _ => rfl) rfl
    rfl rfl kp
  have f2 := AtL.reg v facts src f1 Loop.r16f8 (after := GuardOp.live) (fun _ h => h) kp
  have f3 := AtL.reg v facts src f2 Loop.r16fd (after := GuardOp.live) (fun _ h => h) kp
  have f4 := AtL.reg v facts src f3 Loop.r1700 (after := GuardOp.live) (fun _ h => h) kp
  exact OnRun.ofFull (cov.1.trans steps) f4.paired

end

/-- The Standard input loop on the paired run. -/
theorem updateRows : UpdateRows := by
  intro args h e ret state initial v facts inputs ctx watched tick s cov ready init
  have key : (operation .extract).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args key v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint run
  have hooks : Standard.Update.UpdateHooks initial (saltOf args) inputs (OnRun v) := {
    dispatch := fun sel st steps _ => dispatchHook v facts src sel st steps
    enter := fun sel pres ip steps => enterHook v facts src sel pres ip steps
    load := fun sel st pointer length steps => loadHook v facts src watched sel st pointer length steps
    prepare := fun sel pres ip steps _ => prepareHook v facts src sel pres ip steps
    shortSetup := fun sel pres ip steps => shortSetupHook v facts src sel pres ip steps
    copy := fun sel _ ip target write push one spC pre len low srcC srcBound dstC dstBound =>
      copyHook v facts watched sel ip target write push one spC pre len low srcC srcBound dstC dstBound
    shortFinish := fun sel pres ip steps => shortFinishHook v facts src sel pres ip steps
    finish := fun sel pres ip steps => finishHook v facts src sel pres ip steps
    jump := fun sel sp ip steps land => jumpHook v facts src sel sp ip steps land
    tailDispatch := fun sel pres ip steps => tailDispatchHook v facts src sel pres ip steps
    moved := fun sel pres ip steps => movedHook v facts src sel pres ip steps
    fillSetup := fun sel pres ip steps => fillSetupHook v facts src sel pres ip steps
    fillCount := fun sel pres ip steps => fillCountHook v facts src sel pres ip steps
    compressBuffer := fun sel _ ip write push one spC dst inp sha =>
      compressBufferHook v facts src sel ip write push one spC dst inp sha
    filled := fun sel pres ip steps => filledHook v facts src sel pres ip steps
    select := fun sel sp ip steps land => selectHook v facts src sel sp ip steps land
    bulkSetup := fun sel pres ip steps => bulkSetupHook v facts src sel pres ip steps
    compressInput := fun sel _ ip write push one spC dst inp bound pos sha =>
      compressInputHook v facts src watched sel ip write push one spC dst inp bound pos sha
    tailRegisters := fun sel pres ip steps => tailRegistersHook v facts src sel pres ip steps
    tailSetup := fun sel pres ip steps => tailSetupHook v facts src sel pres ip steps }
  obtain ⟨_,t,_,sel,readyT,done⟩ := Standard.Update.from_initialized_with ctx ready init (OnRun v) hooks cov.onRun
  obtain ⟨tick',covT⟩ := sel.full done.rip (by decide)
  exact ⟨tick',t,covT,readyT,done⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
