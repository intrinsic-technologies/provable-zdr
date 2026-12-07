import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatAccess
import ProvableZdr.Gate.CryptoBridge.AesGcm.RepeatResult
import ProvableZdr.Gate.CryptoBridge.AesGcm.ScalarStep

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open _root_.AesGcm.Spec.Program
attribute [local instance] bodyBindings

structure RepeatEdge (op : RepeatOp) (pc : BitVec 64) (entry : RamState) (j : Nat)
    (inside : Nat → Prop) (watch : BitVec 64 → Prop) (flags : StatusFlag → Prop)
    (tid : Tid) (r t : RamState) (k u : KernelState) (i : StepInputs) : Prop where
  bare : X86.Machine.step r = some (.next t)
  ordinary : Ordinary tid k i u
  cpu : Ascon.AtCPU watch t u
  sameFlags : SameFlags flags t u
  ramReady : ReadyMidRep t
  linuxReady : ReadyMidRepAt 0 false u
  again : t.Repeat_String_Operation = repIterFlag r
  sameRepeat : t.Repeat_String_Operation = u.Repeat_String_Operation
  index : t = nextStates (j+1) entry
  position : RepeatPosition op entry (j+1) u
  loaded : ProgramLoaded t
  raw : (op.effect pc r).Holds (clearRep r) (clearRep t)
  decoded : ∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧
    (row.effect (attemptState k i.bits)).Holds (clearRep k) (clearRep u)
  frame : FootprintFrame (writes k i) inside k u

private theorem repeat_fetch {op : RepeatOp} {pc : BitVec 64} {r k watch}
    (site : (pc.toNat,op) ∈ repeatSites) (ip : r.RIP = pc) (cpu : Ascon.AtCPU watch r k)
    (loaded : ProgramLoaded r) (watched : ∀ j < op.bytes.length, watch (BitVec.ofNat 64 (pc.toNat+j)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external)) :
    CodeIn (codeRange pc op.bytes) r ∧ CodeIn (codeRange pc op.bytes) k ∧
      LinuxUser.Machine.refusal (Attempt.fetch k.external) k.RIP = none := by
  have atK : k.RIP = pc := cpu.rip.symm.trans ip
  have linked := repeat_sites site
  have codeK := fetch_site cpu loaded (ip ▸ linked) (ip ▸ watched) exec
  refine ⟨ram_fetch loaded linked, atK ▸ codeK, ?_⟩
  exact refusal_of_codeAt k op.bytes (eligible.refusal (aesGcm_eligible (atK ▸ linked)))
    (fun j hj => (codeK _ (mem_codeRange k.RIP op.bytes j hj)).2)
    (codeK.below (by cases op <;> decide) (by cases op <;> decide))

/-- Execute one nonempty iteration at any of the six released repeat sites.
The watched aggregate guard supplies the source and its bound supplies the
current store's first-try write permission and owned frame. -/
theorem repeat_edge {op pc entry small r k watch inside flags tid j n}
    (site : (pc.toNat,op) ∈ repeatSites) (start : op.aggregatePre pc {entry with external := small})
    (support : WatchedStore watch small) (atIndex : r = nextStates j entry) (ip : r.RIP = pc)
    (loop : op.loop r (n+1)) (position : RepeatPosition op entry j k)
    (bounded : ∀ wr ∈ (op.aggregate pc entry).writes, ∀ a, wr.component.Covers a → inside a.toNat)
    (cpu : Ascon.AtCPU watch r k) (kept : SameFlags flags r k)
    (ref : KernelData.UserExecution k.external tid) (selected : k.external.userExecution? tid = some ref)
    (linuxReady : ReadyMidRepAt 0 false k) (loaded : ProgramLoaded r)
    (watched : ∀ a < op.bytes.length, watch (BitVec.ofNat 64 (pc.toNat+a)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external))
    (apart : SeparateBacking (LinuxUserProofs.Memory.space k.external))
    (outside : ∀ a : BitVec 64, inside a.toNat → ¬InProgram a)
    (resident : ResidentFootprint (LinuxUserProofs.Memory.space k.external) inside) (i : StepInputs) :
    ∃ t u, RepeatEdge op pc entry j inside watch flags tid r t k u i := by
  have guard := op.loop_guard ip loop
  have rdy : ReadyMidRep r := by cases op <;> exact loop.ready
  have cx : rcx.read r = rcx.read k := congrArg (·[gprIndex 1]) (show r.GPR = k.GPR from cpu.regs)
  have di : rdi.read r = rdi.read k := congrArg (·[gprIndex 7]) (show r.GPR = k.GPR from cpu.regs)
  have nz : rcx.read k ≠ 0 := cx ▸ (show rcx.read r ≠ 0 by cases op <;> exact guard.rcx)
  have low : (rdi.read k).toNat + op.storeWidth ≤ 2^47 := by
    rw [← di]
    cases op <;> exact Nat.le_trans guard.write.low (show (2:Nat)^32 ≤ 2^47 by decide)
  have src := op.source_at start support position cpu nz
  have dst := op.destination_at position nz bounded resident low
  have kGuard := op.process_guard guard cpu src dst i
  have atK : k.RIP = pc := cpu.rip.symm.trans ip
  obtain ⟨codeR, codeK, refusal⟩ := repeat_fetch site ip cpu loaded watched exec
  obtain ⟨t, u, bare, own, cpu', flags', rt, ru, repBit, sameRepeat, effect, mem⟩ :=
    op.iter_step pc (unitStringStride 0) rdy codeR guard ref selected cpu kept i linuxReady.of_inputs
      codeK kGuard refusal src (fun _ _ a _ => apart.noWriteAlias watch a)
  obtain ⟨t', bare', _, _, heldR⟩ := (op.iter_rules (σ := Ram) pc (unitStringStride 0)).1 r rdy codeR guard
  have same : t' = t := Machine.StepResult.next.inj (Option.some.inj (bare'.symm.trans bare))
  subst t'
  have position' := position.next pc i nz effect
  have frame := repeat_iter_frame site (congrArg BitVec.toNat atK) i nz position inside
    (atK ▸ bounded) (atK ▸ effect) (atK ▸ mem) apart
  obtain ⟨row, found, rowEffect⟩ := repeat_nonempty_row site (congrArg BitVec.toNat atK) i nz
  rw [atK] at rowEffect
  have rawEq := op.iter_effect_eq pc cpu i src
  have decoded : (op.effect pc r).writes = writes k i := by
    simp only [writes, BodyTable.writes_of_lookup found, Option.getD_some, rowEffect, rawEq]
  have preserved : ProgramLoaded (clearRep t) := program_after (r := clearRep r) loaded heldR
    (decoded ▸ frame.addresses) outside
  exact ⟨t,u,bare,own,cpu',flags',rt,ru,repBit,sameRepeat,repeat_index_succ atIndex bare,
    position',preserved,heldR,⟨_,found,rowEffect ▸ effect⟩,frame⟩

/-- With RCX initially zero the true paired edge still uses the release row's
register self-writes, and immediately reaches the aggregate end index. -/
theorem repeat_zero_edge {op pc r k watch inside flags tid}
    (site : (pc.toNat,op) ∈ repeatSites) (ip : r.RIP = pc) (zero : rcx.read r = 0)
    (cpu : Ascon.AtCPU watch r k) (kept : SameFlags flags r k) (ready : ReadyToStep r)
    (ref : KernelData.UserExecution k.external tid) (selected : k.external.userExecution? tid = some ref)
    (linuxReady : ReadyToStepAt 0 false k) (loaded : ProgramLoaded r)
    (watched : ∀ a < op.bytes.length, watch (BitVec.ofNat 64 (pc.toNat+a)))
    (exec : ExecutableText (LinuxUserProofs.Memory.space k.external)) (i : StepInputs) :
    ∃ t u, X86.Machine.step r = some (.next t) ∧ Ordinary tid k i u ∧ Ascon.AtCPU watch t u ∧
      SameFlags flags t u ∧ ReadyToStep t ∧ ReadyToStepAt 0 false u ∧
      t = nextStates (max (rcx.read r).toNat 1) r ∧ ProgramLoaded t ∧
      (∃ row, AesGcmBody.table.lookup k.RIP.toNat = some row ∧
        (row.effect (attemptState k i.bits)).Holds (clearRep k) (clearRep u)) ∧ FootprintFrame (writes k i) inside k u := by
  have atK : k.RIP = pc := cpu.rip.symm.trans ip
  have cx : rcx.read r = rcx.read k := congrArg (·[gprIndex 1]) (show r.GPR = k.GPR from cpu.regs)
  have z : rcx.read k = 0 := cx.symm.trans zero
  obtain ⟨codeR, codeK, refusal⟩ := repeat_fetch site ip cpu loaded watched exec
  obtain ⟨t,u,bare,own,after,flags',rt,ru,zR,zU,empty,heldK⟩ := op.zero_step_effect pc codeR ready.midRep
    ⟨ip,zero⟩ ref selected cpu kept i linuxReady.readyMidRepAt.of_inputs codeK refusal inside
  have exactK : u.external = k.external := empty.exactMem
  have frame := repeat_zero_frame site (congrArg BitVec.toNat atK) i z inside exactK
  have row := repeat_zero_row site (congrArg BitVec.toNat atK) i z (atK ▸ heldK)
  have memR := (op.zero_rules (σ := Ram) pc).2 r ready.midRep codeR ⟨ip,zero⟩ t bare
  have same : t.external = r.external := memR
  have index : t = nextStates (max (rcx.read r).toNat 1) r := by
    rw [zero]
    exact (nextState_of_step bare).symm
  exact ⟨t,u,bare,own,after,flags',rt.ready zR,ru.ready zU,index,fun a b h => same ▸ loaded a b h,row,frame⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
