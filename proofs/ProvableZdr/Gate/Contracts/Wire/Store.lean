import ProvableZdr.Gate.Contracts.Wire.Decision
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Gate.Proof.GateCase
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open X86 UserProcess X86Proofs
open ProvableZdr.Gate.Contracts.Wire

/-- Post-store readbacks used by the endpoint. The terminal region is live
only after an actual pause witness. Image bytes are restricted to the file
extent of read-only PT_LOAD segments in PID 1's address space. -/
structure StoreReads (h : List Edge) (s u : KernelState) : Prop where
  file : ∀ page ∈ s.external.fileSystem.pages, ∀ off, off < BackingStore.pageSize →
    u.external.backing.read page off = s.external.backing.read page off
  image : ∀ space, s.external.space? ⟨0⟩ = some space →
    ∀ seg ∈ Qemu.image.loads, seg.permissions.write = false → ∀ off < seg.filesz,
      space.readByte? u.external.backing .read (seg.vaddr + off) =
        space.readByte? s.external.backing .read (seg.vaddr + off)
  scalar : memory u pid1 0x451040 32 = memory s pid1 0x451040 32
  terminal : (Control.AtPause s ∨ ∃ e ∈ h, Control.AtPause e.before) →
    ∀ addr, ByteScrub.terminal.dst.toNat ≤ addr → addr < ByteScrub.terminal.dst.toNat + ByteScrub.terminal.count →
      Control.gateByte u addr = Control.gateByte s addr

private theorem allocation_after (s : KernelState) (ws : List Write) :
    (applyWrites s ws).external.backing.nextPage = s.external.backing.nextPage := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons,ih]
    rcases w with @⟨n,op,val⟩
    cases op <;> first | rfl | exact nextPage_memStore ..

private theorem image_store {h s u i backing} (old : Control.ImageLayout h s)
    (store : u.external = {s.external with backing}) (extent : s.external.backing.nextPage ≤ u.external.backing.nextPage)
    (cut : StoreReads h s u) : Control.ImageLayout (h ++ [⟨s,.run i,u,[]⟩]) u := by
  obtain ⟨arg,config,choice,sp,boot,vm,size,mapped⟩ := old.source
  refine ⟨?_,arg,config,choice,sp,?_,?_,Nat.le_trans size extent,?_⟩
  · intro t existsTask
    exact old.taskSpace t (by rw [store] at existsTask; exact existsTask)
  · cases h <;> exact boot
  · rw [store]; exact vm
  · intro seg inside off bound
    obtain ⟨mapping,bytes⟩ := mapped seg inside off bound
    exact ⟨mapping,fun ro valid => (cut.image sp vm seg inside ro off valid).trans (bytes ro valid)⟩

/-- The destination facts needed for ordinary stores beyond the dispatcher
table, including calls and jumps within the release text. -/
structure StoreTarget (h : List Edge) (u : KernelState) : Prop where
  wire : u.RIP.toNat ∉ Successor.wirePCs
  record : ¬ (ReleasePC.recordScrub ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ ReleasePC.recordBack)
  stos : u.RIP.toNat ∉ ReleasePC.stos
  pause : u.RIP.toNat ∉ ReleasePC.pauseLoop
  killCall : u.RIP.toNat ∉ ReleasePC.killCalls
  killSyscall : u.RIP.toNat ≠ ReleasePC.killSyscall
  stack : ((0x4011b1 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x4057e4) ∨
      (0x4057f6 ≤ u.RIP.toNat ∧ u.RIP.toNat < 0x405e1f)) → (u.regValue .rsp).toNat = Control.phaseSP
  clock : ((0x4036d3 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x403761) ∨ u.RIP = 0x40398d) →
    (u.regValue .rbx).toNat = 0x44e040
  externalCall : u.RIP.toNat ∉ ReleasePC.cryptoCalls.map Prod.fst
  sealCall : u.RIP.toNat ∉ [0x401547,0x401319,0x403af3,0x40659f]
  lifetime : ∀ tid, outstandingChild h = some tid → ChildWindow u.RIP.toNat
  owner : enterSite u = none

theorem StoreTarget.of_main {h u} (active : gateUser u) (interior : Successor.MainInterior u.RIP.toNat)
    (owner : enterSite u = none) : StoreTarget h u := by
  obtain ⟨wire,record,stos,pause,call,sys,lo,hi⟩ := interior
  have dispatch := Successor.dispatcher_main active (by omega : u.RIP.toNat < 0x4011b1)
  have ctx := Control.activeContext active.1 active.2
  refine ⟨wire,record,stos,pause,call,sys,dispatch.stack _ ctx,dispatch.clockSession _ ctx,?_,?_,
    fun _ _ => .inl ⟨lo,hi⟩,owner⟩
  · have lower : ∀ pc ∈ ReleasePC.cryptoCalls.map Prod.fst, 0x4011b1 ≤ pc := by decide +kernel
    intro mem; have := lower _ mem; omega
  · intro mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; omega

private theorem dispatcher_of_target {h u} (user : gateUser u) (dst : StoreTarget h u) : Control.DispatcherFrame u := by
  have selected := Control.activeContext user.1 user.2
  constructor <;> intro ctx get <;> cases Option.some.inj (selected.symm.trans get)
  · exact dst.stack
  · exact dst.clock
  · intro toPC ret member
    exact (dst.externalCall (List.mem_map_of_mem (f := Prod.fst) member)).elim
  all_goals
    intro atPC
    change u.RIP = _ at atPC
    exact (dst.sealCall (by rw [atPC]; decide)).elim

private theorem store_post {h s w i u} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (step : Engine.step P s (.run i) = .next u [])
    {eff : KernelState → X86Proofs.Effect} (held : (eff (attemptState s i.bits)).Holds s u)
    (frame : u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external)
    (gate : Control.GateInstruction u) (cut : StoreReads h s u) (dst : StoreTarget h u)
    (off : OutsideCuts u.RIP.toNat) : Quiet h s w (.run i) := by
  let e := Edge.mk s (.run i) u []
  obtain ⟨backing,store⟩ := held.agrees.grow
  have extent : s.external.backing.nextPage ≤ u.external.backing.nextPage := by
    rw [frame,allocation_after]
    exact Nat.le_refl _
  have user : gateUser u := by rw [gateUser,store]; exact active
  obtain ⟨rx,mon⟩ := Successor.run_observations (h := h) (i := i) active.1
    (show u.external.drivers.nsmRequests = s.external.drivers.nsmRequests by rw [store])
  have own : siteAt (h ++ [e]) u = siteAt h s := by simp [siteAt,dst.owner,List.foldl_append,e]
  have wire := Successor.wire_away (e := e) (v := w) (inv.endpoint.refined.wire hist) user dst.wire dst.record
    (own ▸ id) (by rw [mon]) rx cut.scalar
  have ref := Successor.backing_with_wire inv active step store extent
    (image_store inv.endpoint.refined.machine.images store extent cut) (fun seen filled addr lo hi => (cut.terminal seen addr lo hi).trans (filled addr lo hi)) held.agrees.rest
    gate dst.stos dst.pause dst.killCall dst.killSyscall (dispatcher_of_target user dst) dst.lifetime wire
  unfold Quiet
  rw [step]
  exact store_effect_away inv hist active store ⟨by rw [store],cut.file⟩ off ref.2

/-- The evaluated register writes, or the readbacks required of a memory
store, together with the corresponding PC cuts. -/
inductive OrdinaryTarget (h : List Edge) (s u : KernelState) (writes : List Write) : Prop where
  | registers (onlyRegs : ∀ x ∈ writes, x.component.isMem = false)
      (destination : RegisterTarget s u) : OrdinaryTarget h s u writes
  | store (reads : StoreReads h s u) (destination : StoreTarget h u) : OrdinaryTarget h s u writes

/-- Run the actual engine step using the fetched lift and the evaluated write
list. At a memory-writing instruction the caller identifies its readback cut.
Both paths produce the old cursor, the old plan, and an empty NSM observation. -/
theorem ordinary_run {h s w} (inv : Invariant installed h s w) (hist : h ≠ [])
    (active : gateUser s) (i : StepInputs) {code : CodeMap} {pre : KernelState → Prop}
    {eff : KernelState → X86Proofs.Effect} (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (cert : StepEffectAt i.tsc i.pageFaultPresent pre code eff)
    (exactWrites : StepExactAt i.tsc i.pageFaultPresent pre code eff)
    (textIn : ∀ x ∈ code, x ∈ Img.code) (guard : pre (attemptState s i.bits))
    (allowed : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (target : ∀ u, ReadyToStepAt i.tsc i.pageFaultPresent u →
      (eff (attemptState s i.bits)).Holds s u →
      u.external = (applyWrites s (eff (attemptState s i.bits)).writes).external →
      Control.GateInstruction u ∧ OutsideCuts u.RIP.toNat ∧ OrdinaryTarget h s u (eff (attemptState s i.bits)).writes) :
    Quiet h s w (.run i) := by
  obtain ⟨task,execution,_⟩ := inv.endpoint.refined.machine.user active
  obtain ⟨u,step,next,held,frame⟩ := engineStep_of_stepExact s pid1 task i execution ready
    cert exactWrites (inv.endpoint.refined.machine.fetch active textIn) guard allowed
  obtain ⟨gate,off,whereTo⟩ := target u next held frame
  cases whereTo with
  | registers writes destination => exact register_post inv hist active step held frame writes gate destination off
  | store reads destination => exact store_post inv hist active step held frame gate reads destination off

end ProvableZdr.Gate.Proof.GateCase
