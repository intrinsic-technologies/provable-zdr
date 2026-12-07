import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeatStep
import ProvableZdr.Gate.CryptoBridge.Walk.BlockInduction
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.CopyRepeat
open Proof Proof.Crypto Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Spec Spec.Gate
open CryptoBridge.P256Body (CopySite movsb_prefix movsq_prefix)
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem rawPrefix (site : CopySite) {b : ReturnBoundary} {s : RamState} {j remaining : Nat}
    (stride : Prelude.UnitStringStride bodyBindings) (h : site.loop s (j+remaining+1)) (away : s.RIP ≠ b.rip) :
    _root_.Crypto.RawPrefix b s j fun t => site.loop t (remaining+1) ∧ t.RIP = s.RIP ∧
      rsi.read t = rsi.read s + BitVec.ofNat 64 (site.width*j) ∧
      rdi.read t = rdi.read s + BitVec.ofNat 64 (site.width*j) := by
  cases site with
  | headBytes | tailBytes => simpa only [CryptoBridge.P256Body.CopySite.width, CryptoBridge.P256Body.CopySite.loop, Nat.one_mul] using movsb_prefix stride h away
  | words => exact movsq_prefix stride h away

private theorem iterationGuard (site : CopySite) {releasePC : BitVec 64} {r n} (loop : site.loop r (n+1)) (ip : r.RIP = releasePC) :
    (copyRepeatOp site).pre releasePC r := by
  cases site <;> unfold CryptoBridge.P256Body.CopySite.loop at loop
  all_goals
    have sl := loop.srcLow
    have dl := loop.dstLow
    refine ⟨⟨ip,loop.df,MemReadable.readable ⟨by omega,fun i h => loop.srcMem i (by omega)⟩,
      MemWritable.writable ⟨by omega,fun i h => loop.dstMem i (by omega),?_⟩⟩,loop.rcx_ne (by omega)⟩
    have apart := loop.dstTables
    first | omega | apply PageTableEntriesApart.of_frames; omega

private theorem CopyMidReady.peer {r p k u live} (rd : CopyMidReady live r p k) (same : SameProcessView k u) :
    CopyMidReady live r p u := by
  refine ⟨rd.ram,rd.shadow,?_,same.cpu ▸ rd.flags,same.cpu ▸ rd.shadowFlags⟩
  rw [same.cpu]
  exact EngineProjection.ready_replaceKernel (clearRep k) _ _ _ rd.kernel

private theorem stringLastPC {text} {table : BodyTable text} {b watch inside r p k i t q u} (op : AesGcm.RepeatOp) {releasePC : BitVec 64}
    (reg : StringRow table op releasePC) (ip : k.RIP = releasePC) (count : rcx.read (attemptState k i.bits) = 1#64)
    (owned : KeyOwned table b watch inside r p k i t q u) : t.RIP = releasePC + BitVec.ofNat 64 op.bytes.length := by
  obtain ⟨row,found,_,_,held⟩ := owned.decoded
  obtain ⟨fixed,matchPC,_,_,eff⟩ := reg.row
  rw [ip] at found
  cases Option.some.inj (found.symm.trans matchPC)
  have next : (row.effect (attemptState k i.bits)).rip = releasePC + BitVec.ofNat 64 op.bytes.length := by
    rw [eff]
    cases op <;> simp only [stringRowEffect,repMovsStepEffect,repStosStepEffect,count,repMovsIterEffect,repStosIterEffect] <;> rfl
  rcases held with h | h <;> exact owned.fullCPU.rip.trans (h.rip.trans next)

/-- Run all hardware iterations of one of the three memcpy REP instructions.
The count and phase-entry registers come from the selected raw invocation.
The last iteration restores ordinary readiness, including on Linux. -/
theorem stringPhasePrefix {w h e ret state initial f g n m tick start count live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (op : AesGcm.RepeatOp) {releasePC : BitVec 64} (reg : StringRow (keyBodyTable w key) op releasePC)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick releasePC live)
    (path : Advances (returnBoundary initial) tick initial start) (pc : start.RIP = releasePC)
    (cnt : rcx.read start = BitVec.ofNat 64 count)
    (away : releasePC ≠ (returnBoundary initial).rip)
    (after : releasePC + BitVec.ofNat 64 op.bytes.length ≠ (returnBoundary initial).rip)
    (iterations : ∀ j remaining, j+remaining+1 = count → _root_.Crypto.RawPrefix (returnBoundary initial) start j
      (fun r => r.RIP = releasePC ∧ rcx.read r = BitVec.ofNat 64 (remaining+1) ∧ op.pre releasePC r ∧
        (∀ a < op.sourceWidth, v.watch (rsi.read r + BitVec.ofNat 64 a)) ∧
        ∀ a < op.storeWidth, frame w e (rdi.read r + BitVec.ofNat 64 a).toNat)) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+max count 1) (releasePC + BitVec.ofNat 64 op.bytes.length) live := by
  by_cases empty : count = 0
  · subst count
    apply RegisterEffect.AtPC.advance src base
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,rd,next⟩ := stringZeroStep key v dep ep call machine valid fp src here op reg
      (cur.fullCPU.rip.symm.trans pc) cnt (base.paired.2 here) i
    exact ⟨t,q,u,owned,rd,next⟩
  have pos : 0 < count := by omega
  rw [Nat.max_eq_left pos]
  let donePC := releasePC + BitVec.ofNat 64 op.bytes.length
  let Holds (j : Nat) (r p : RamState) (k : KernelState) := CopyMidReady live r p k ∧
    (j = tick+count → KeyReady live r p k ∧ r.RIP = donePC)
  have beginH {r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k) : Holds tick r p k := by
    have rd := base.paired.2 here
    exact ⟨⟨rd.ram.midRep,rd.shadow.midRep,rd.kernel.readyMidRepAt,rd.flags,rd.shadowFlags⟩,by omega⟩
  have peerH {j r p k u} (same : SameProcessView k u) (old : Holds j r p k) : Holds j r p u :=
    ⟨old.1.peer same,fun endAt => ⟨((old.2 endAt).1).peer same,(old.2 endAt).2⟩⟩
  have advance {j r p k} (lo : tick ≤ j) (hi : j < tick+count)
      (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after j r p k) (old : Holds j r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
        Holds (j+1) t q u := by
    let off := j-tick
    let remaining := count-(off+1)
    have within : off+remaining+1=count := by dsimp [off,remaining]; omega
    have reachAt : tick+off=j := by dsimp [off]; omega
    have localReach : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (tick+off) r p k := reachAt ▸ here
    obtain ⟨rip,cntR,guard,source,dest⟩ := localReach.blockObservation path (iterations off remaining within)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have ip : k.RIP = releasePC := cur.fullCPU.rip.symm.trans rip
    have cx : rcx.read (attemptState k i.bits) = rcx.read r := congrArg (fun g => g[gprIndex 1]) cur.fullCPU.regs.symm
    have destination : rdi.read k = rdi.read r := congrArg (fun g => g[gprIndex 7]) cur.fullCPU.regs.symm
    obtain ⟨t,q,u,owned,mid,rt,qr,uk⟩ := stringIterStep key v dep ep call machine valid fp src here op reg ip
      guard source (destination ▸ dest) away after old.1 i
    refine ⟨t,q,u,owned,mid,?_⟩
    intro finish
    have rem0 : remaining = 0 := by dsimp [remaining,off]; omega
    have last : rcx.read r = 1#64 := by simpa only [rem0] using cntR
    have stopped : t.Repeat_String_Operation = false := rt.trans (by simp [repIterFlag,last])
    exact ⟨⟨mid.ram.ready stopped,mid.shadow.ready (qr.trans stopped),mid.kernel.ready (uk.trans stopped),
      mid.flags,mid.shadowFlags⟩,stringLastPC op reg ip (cx.trans last) owned⟩
  have invariant {j r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after j r p k) (lo : tick ≤ j) (hi : j ≤ tick+count) : Holds j r p k :=
    here.blockInduction src Holds beginH (fun view st => peerH view st) advance lo hi
  refine ⟨⟨?_,fun here => ((invariant here (by omega) (by omega)).2 rfl).1⟩,
    fun here => ((invariant here (by omega) (by omega)).2 rfl).2⟩
  intro j r p k here hi i
  by_cases early : j < tick
  · exact base.paired.1 here early i
  obtain ⟨t,q,u,owned,_⟩ := advance (by omega) hi here (invariant here (by omega) (by omega)) i
  exact ⟨t,q,u,owned⟩

theorem copyPhasePrefix {w h e ret state initial f g n m tick start count live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : CopySite) {releasePC : BitVec 64} (reg : CopyRepeatRow (keyBodyTable w key) site releasePC)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick releasePC live)
    (path : Advances (returnBoundary initial) tick initial start) (pc : start.RIP = releasePC)
    (cnt : rcx.read start = BitVec.ofNat 64 count) (loop : 0 < count → site.loop start count)
    (away : releasePC ≠ (returnBoundary initial).rip)
    (after : releasePC + BitVec.ofNat 64 site.length ≠ (returnBoundary initial).rip)
    (source : ∀ j < site.width*count, v.watch (rsi.read start + BitVec.ofNat 64 j))
    (dest : ∀ j < site.width*count, frame w e (rdi.read start + BitVec.ofNat 64 j).toNat) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+max count 1) (releasePC + BitVec.ofNat 64 site.length) live := by
  have width : (copyRepeatOp site).storeWidth = site.width := by cases site <;> rfl
  have readWidth : (copyRepeatOp site).sourceWidth = site.width := by cases site <;> rfl
  have bytes : (copyRepeatOp site).bytes.length = site.length := by cases site <;> rfl
  rw [← bytes] at after ⊢
  apply stringPhasePrefix key v dep ep call machine valid fp src (copyRepeatOp site) reg.stringRow base path pc cnt away after
  intro j rem within
  apply (rawPrefix site (unitStringStride 0) (within ▸ loop (by omega)) (pc ▸ away)).map
  rintro t ⟨inv,ip,si,di⟩
  have bound := Nat.mul_le_mul_left site.width (show j+1 ≤ count by omega)
  rw [Nat.mul_succ] at bound
  refine ⟨ip.trans pc,by cases site <;> exact inv.counter,iterationGuard site inv (ip.trans pc),?_,?_⟩
  · intro a ha
    rw [readWidth] at ha
    rw [si,BitVec.add_assoc,← BitVec.ofNat_add]
    exact source _ (by omega)
  · intro a ha
    rw [width] at ha
    rw [di,BitVec.add_assoc,← BitVec.ofNat_add]
    exact dest _ (by omega)

end ProvableZdr.Gate.CryptoBridge.CopyRepeat
