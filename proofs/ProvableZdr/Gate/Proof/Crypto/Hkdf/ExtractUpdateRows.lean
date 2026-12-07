import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractLoopRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandCompare
import Hkdf.Proofs.Standard.Traced.Update.Hooks

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A raw state on the paired run. -/
abbrev Sel {e : Edge} {initial} (v : EntryView e.after initial) (t : RamState) : Prop := ∃ n, Covered v n t

/-- The three stack comparisons of the input loop against the input count at RSP+8. -/
inductive LoopCompare where | dispatch | finishShort | finishLong

namespace LoopCompare

def pc : LoopCompare → BitVec 64 | .dispatch => 0x20001601 | .finishShort => 0x2000163e | .finishLong => 0x20001709

def length : LoopCompare → Nat | .dispatch => 6 | _ => 5

def operand (site : LoopCompare) : ScalarLoad := ⟨site.pc,site.length,.sib 4 none 0 (.d8 8),64,14⟩

private def compare (site : LoopCompare) (reg word : BitVec 64) : StatusFlags :=
  match site with | .dispatch => cmpSpec word 0 | _ => cmpSpec word reg

def effect {σ} [PhysicalMemory σ] (site : LoopCompare) (s : X86.State σ) : X86Proofs.Effect :=
  { rip := site.pc + BitVec.ofNat 64 site.length, flags := some (.ofStatusFlags
      (site.compare s.GPR[gprIndex 14] (memLoad s.external (site.operand.addr s) 64))) }

theorem registered (site : LoopCompare) : StackRow.Matched HkdfBody.table site.pc
    (DataLoadPre site.pc site.operand.addr 8) (ForAllInputs (DataLoadPre site.pc site.operand.addr 8))
    site.effect site.effect := by
  cases site <;> exact StackRow.register rfl rfl rfl

theorem atDepth {e : Edge} {h ret state initial args tick live f g n m} (site : LoopCompare)
    (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (start : StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live site.pc 520) :
    AtFrame v (tick+1) (site.pc+BitVec.ofNat 64 site.length) := by
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick site.pc live := ⟨start.paired,fun h => (start.position h).1⟩
  apply RegisterEffect.AtPC.withStack src start _ (by cases site <;> exact ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  apply atPC.advance src
  intro r p k here i
  have rd := start.paired.2 here
  obtain ⟨_,wrapper⟩ := facts.valid
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,rules,rg,kg,raw,kern,safe,len⟩ := site.registered.row
  have ip : k.RIP = site.pc := cur.fullCPU.rip.symm.trans (start.position here).1
  have addr : site.operand.addr r = stackPtr initial-BitVec.ofNat 64 512 := by
    have sp := (start.position here).2
    cases site <;> (change stackPtr r + 8 = stackPtr initial - 512; rw [sp]; bv_omega)
  have fit : 512 ≤ Wrapper.extract.stackBudget := by decide
  have top : 8 ≤ 512+8 := by omega
  have mem := P256.Proofs.Program.stack_sub_readable wrapper.stack fit top
  have read : MemReadable r (site.operand.addr r) 8 :=
    addr ▸ P256.Proofs.Program.readable_of_grow mem (fun a => (here.backed a).1)
  have resident := keyResidentAtEntry .extract v facts.reached facts.endpoint facts.call facts.footprint
  have watch (j : Nat) (hj : j < 8) : v.watch (site.operand.addr r + BitVec.ofNat 64 j) := by
    apply ScalarStore.watchFootprint facts.footprint src resident
    · have bound := read.low
      have small : (BitVec.ofNat 64 j).toNat = j := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add_of_lt (by rw [small]; omega),small]
      omega
    · apply stackBytesInsideEntry (im := .hkdf) .extract v wrapper.stack fit (by decide : 8 ≤ 512)
      exact addr ▸ (show (Component.mem (site.operand.addr r) 8).Covers _ from ⟨j,hj,rfl⟩)
  have width : site.operand.bits/8 = 8 := by cases site <;> decide
  obtain ⟨rp,sp,kp,shadow⟩ := Compression.operandGuards (w := .extract) (by decide) v facts.footprint
    src here site.operand ip (by rw [width]; exact read) (by rw [width]; exact watch) i
  rw [width] at rp sp kp shadow
  have project {a} (cpu : Ascon.AtCPU v.watch a k)
      (watched : ∀ j < 8, v.watch (site.operand.addr a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    have ea : site.operand.addr (attemptState k i.bits) = site.operand.addr a := site.operand.addr_eq cpu.regs.symm
    have same : site.effect a = site.effect (attemptState k i.bits) := by
      simp only [effect,ea,regs,cpu.bytes.load (site.operand.addr a) 64 watched]
    rw [← same]
    refine ⟨rfl,rfl,?_⟩
    intro f _
    cases f <;> exact ⟨_,rfl,rfl⟩
  have empty : (row.ramEffect r).writes = [] := raw ▸ rfl
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .extract) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (ip ▸ found) rules safe len rd.ram rd.shadow rd.kernel
    i (rg ▸ rp) (rg ▸ sp) (kg ▸ kp) (project cur.fullCPU watch) (project cur.smallCPU shadow)
    (fun _ h => (List.not_mem_nil (empty ▸ h)).elim) (fun _ h => (List.not_mem_nil (empty ▸ h)).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end LoopCompare

/-- The block counter update at RSP+216: INC on the fill path, ADD RDX on the bulk path. -/
theorem counterStep {e : Edge} {h ret state initial args tick f g n m} (bulk : Bool) (pc : BitVec 64)
    (registered : (⟨pc,8,.sib 4 none 0 (.d32 0xd8),64,if bulk then .add (.reg 2) else .increment⟩ : ScalarStore).Registered
      HkdfBody.table) (v : EntryView e.after initial) (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (kept : RegisterEffect.PreservesStack HkdfBody.table pc) {live : StatusFlag → Prop}
    (carry : bulk = false → live .CF)
    (base : StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick live pc 520) : AtFrame v (tick+1) (pc + 8) := by
  let x : ScalarStore := ⟨pc,8,.sib 4 none 0 (.d32 0xd8),64,if bulk then .add (.reg 2) else .increment⟩
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick x.pc live := ⟨base.paired,fun here => (base.position here).1⟩
  apply RegisterEffect.AtPC.withStack src base _ kept
  apply atPC.advance src
  intro r p k here i
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have before := base.paired.2 here
  have addr : x.addr r = stackPtr initial-BitVec.ofNat 64 304 := by
    change stackPtr r + 216 = _
    rw [(base.position here).2]; bv_omega
  have mem := P256.Proofs.Program.stack_sub_writable8 wrap.stack (offset := 304)
    (fun a hit page => (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2 a hit (.inr page)) (by decide) (by decide)
  have grown := P256.Proofs.Program.writable_of_grow mem (fun a => (here.backed a).1)
  have width : x.bits/8 = 8 := by show 64/8 = 8; rfl
  have data : DataWritable r (x.addr r) (x.bits/8) := by
    rw [addr,width]
    exact ⟨grown.low,grown.mem,grown.tables⟩
  have noInput (fl) : ScalarStore.Incoming x.op GuardOp.live fl → live fl := by
    cases bulk <;> rintro ⟨_,contra⟩ <;> contradiction
  have use (fl) (hf : fl ∈ ScalarStore.flagReads x.op) : live fl := by
    cases bulk with
    | true => exact (List.not_mem_nil hf).elim
    | false =>
      obtain rfl : fl = .CF := List.mem_singleton.mp hf
      exact carry rfl
  have ready := (show KeyReady (ScalarStore.Incoming x.op GuardOp.live) r p k from
    ⟨before.ram,before.shadow,before.kernel,fun fl h => before.flags fl (noInput fl h),
      fun fl h => before.shadowFlags fl (noInput fl h)⟩)
  obtain ⟨t,q,u,owned,rd,held,_⟩ := ScalarStore.atDestination (w := .extract) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src here registered (cur.fullCPU.rip.symm.trans (base.position here).1)
    ready (ScalarStore.inputs_of_flags (fun fl h => before.flags fl (use fl h)))
    (ScalarStore.inputs_of_flags (fun fl h => before.shadowFlags fl (use fl h)))
    (by cases bulk <;> intro _ _ <;> trivial) data
    (fun a hit => stackBytesInsideEntry (im := .hkdf) .extract v wrap.stack (offset := 304) (bytes := 8) (by decide) (by omega)
      (by rwa [addr,width] at hit)) i
  exact ⟨t,q,u,owned,rd,held.rip.trans (by cases bulk <;> rfl)⟩


/-- Stack depth 520 inside the Standard body, with the flags both machines agree on. -/
abbrev AtL {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (live : StatusFlag → Prop) :=
  StackPush.Located HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    tick live pc 520

theorem weakenPrefix {text} {table : BodyTable text} {inside b watch full small origin tick} {live weaker : StatusFlag → Prop}
    (old : PairedPrefix table inside b watch full small origin tick live) (sub : ∀ f, weaker f → live f) :
    PairedPrefix table inside b watch full small origin tick weaker := by
  refine ⟨old.1,?_⟩
  intro r p k here
  have rd := old.2 here
  exact ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f (sub f h),fun f h => rd.shadowFlags f (sub f h)⟩

theorem locate {e : Edge} {initial tick s pc live} {v : EntryView e.after initial}
    (path : Advances (returnBoundary initial) tick initial s)
    (paired : PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live) (ip : s.RIP = pc) (sp : stackPtr s = stackPtr initial-520) : AtL v tick pc live := by
  refine ⟨paired,?_⟩
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans path)
  exact ⟨ip,sp⟩

section
variable {e : Edge} {h ret state initial args f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .extract args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
include facts src

theorem AtL.reg {tick pc next action before after} (atPC : AtL v tick pc before)
    (row : RegisterEffect.Registered HkdfBody.table pc next action) (flags : action.supplies before after)
    (kept : RegisterEffect.PreservesStack HkdfBody.table pc) : AtL v (tick+1) next after := by
  apply RegisterEffect.AtPC.withStack src atPC _ kept
  exact RegisterEffect.AtPC.step (w := .extract) (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint src ⟨atPC.paired,fun h => (atPC.position h).1⟩ row flags

/-- A direct branch whose condition reads only flags both machines agree on. -/
theorem AtL.branch {tick pc len off live} {op : AesGcm.DirectBranch} (atPC : AtL v tick pc live)
    (row : GuardOp.Registered HkdfBody.table pc (.branch op len off)) (reads : ∀ flag ∈ op.flags, live flag) :
    PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) live := by
  have bound : (branchTarget pc len off).toNat < 2^32 := row.operands.1
  obtain ⟨row,found,rules,rg,kg,raw,kern,safe,sz⟩ := row.row
  apply PairedPrefix.extend src atPC.paired (Nat.le_succ _)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick := by omega
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ip := cur.fullCPU.rip.symm.trans (atPC.position here).1
  obtain ⟨rgR,kgK⟩ := op.pre (cur.fullCPU.rip.trans ip) ip bound i
  have rgP := (op.pre (cur.smallCPU.rip.trans ip) ip bound i).1
  have project {a : RamState} (same : SameFlags live a k) :
      ProjectedEffects live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    exact op.projected pc len off (fun flag mem => same flag (reads flag mem)) same i
  have empty : (row.ramEffect r).writes = [] := by rw [raw]; cases op <;> rfl
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .extract) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (ip ▸ found) rules safe sz ready.ram ready.shadow ready.kernel
    i (rg ▸ rgR) (rg ▸ rgP) (kg ▸ kgK) (project ready.flags) (project ready.shadowFlags)
    (fun _ mem => (List.not_mem_nil (empty ▸ mem)).elim) (fun _ mem => (List.not_mem_nil (empty ▸ mem)).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩⟩

/-- A branch after an instruction that defines every flag except AF. -/
theorem AtL.jump {tick pc len off} {op : AesGcm.DirectBranch} (atPC : AtL v tick pc GuardOp.live)
    (row : GuardOp.Registered HkdfBody.table pc (.branch op len off)) :
    PairedPrefix HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) GuardOp.live :=
  AtL.branch v facts src atPC row (fun _ mem eq => row.operands.2 (eq ▸ mem))

private def incEffect {σ} [PhysicalMemory σ] (pc : BitVec 64) : X86.State σ → X86Proofs.Effect := incR64Effect pc 14

/-- INC R14 at either end of an input iteration. It reads the incoming carry. -/
theorem AtL.incIndex {tick pc}
    (row : StackRow.Matched HkdfBody.table pc (fun r => r.RIP = pc) (fun k => k.RIP = pc) (incEffect pc) (incEffect pc))
    (kept : RegisterEffect.PreservesStack HkdfBody.table pc)
    (base : AtL v tick pc GuardOp.live) : AtL v (tick+1) (pc+3) GuardOp.live := by
  have atPC : RegisterEffect.AtPC HkdfBody.table (callFrame .extract e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live := ⟨base.paired,fun here => (base.position here).1⟩
  apply RegisterEffect.AtPC.withStack src base _ kept
  obtain ⟨row,found,rules,rg,kg,raw,kern,free,len⟩ := row.row
  apply atPC.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := atPC.paired.2 here
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (atPC.rip here)
  have project {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags GuardOp.live a k) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    have cf : (StatusFlags.ofRFLAGS a.RFLAGS).CF = (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS).CF :=
      flags .CF (by intro impossible; cases impossible)
    have same : incEffect pc a = incEffect pc (attemptState k i.bits) := by
      simp only [incEffect,incR64Effect,incSpec,Operand.read,regs,cf] <;> rfl
    rw [same]
    refine ⟨rfl,rfl,?_⟩
    intro f _
    cases f <;> exact ⟨_,rfl,rfl⟩
  have writes := RegisterEffect.writesOfRegisters (e := row.ramEffect r) (by rw [raw]; rfl)
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .extract) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (by rw [ip]; exact found) rules free len ready.ram ready.shadow ready.kernel
    i (by rw [rg]; exact atPC.rip here) (by rw [rg]; exact cur.smallCPU.rip.trans ip) (by rw [kg]; exact ip)
    (project cur.fullCPU ready.flags) (project cur.smallCPU ready.shadowFlags)
    (fun wr mem => (writes wr mem).1) (fun wr mem a hit => ((writes wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end

theorem inc163b : StackRow.Matched HkdfBody.table 0x2000163b (fun r => r.RIP = 0x2000163b) (fun k => k.RIP = 0x2000163b)
    (incEffect 0x2000163b) (incEffect 0x2000163b) := StackRow.register rfl rfl rfl
theorem inc1706 : StackRow.Matched HkdfBody.table 0x20001706 (fun r => r.RIP = 0x20001706) (fun k => k.RIP = 0x20001706)
    (incEffect 0x20001706) (incEffect 0x20001706) := StackRow.register rfl rfl rfl

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract
