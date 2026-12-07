import LinuxUserProofs.Memory.Location
import LinuxUserProofs.Memory.Regions
import ProvableZdr.Gate.Proof.Machine.ParentBss
import ProvableZdr.Gate.Proof.Machine.ChildResume
import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Proof.Network
import ProvableZdr.Gate.Contracts.Socket.StepCases

/-!
# Core kernel invariant and `AvoidRel` combinators for live return slots

`PrefixData k` bundles the kernel-level invariants that hold at every reached `Invariant` state
(peer page isolation, default signal dispositions, empty seccomp filters, no rseq registration or
notification, no pending execs / `.exec` / `.starting` phases, `GateWait` for every blocked task,
`Pid1Settled` for PID 1, AF_VSOCK-only sockets, `NoKvm`, and `ParentBssValid`).

`AvoidRel P k u` is a reflexive, transitive relation on `KernelData` expressing that a transition
from `k` to `u` preserves `PrefixData` and preserves PID 1's BSS byte at every address satisfying
`Pid1BssAddress a ∧ P a`.  Every peer step, non-writing PID 1 step, and PID 1 `copyToUser` whose
target range is disjoint from `P` satisfies `AvoidRel P`.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls CallSetup

/-! ## Pure-kernel BSS byte observation and `ParentBssValid` -/

/-- `Control.gateByte` expressed directly on `KernelData`. -/
def gateByteData (k : KernelData) (addr : Nat) : Option UInt8 := do
  let t ← k.task? pid1
  let space ← k.space? t.space
  if AddressSpace.isUserAddress addr then space.readByte? k.backing .read addr else none

theorem gateByte_eq_data (s : KernelState) (addr : Nat) :
    Control.gateByte s addr = gateByteData s.external addr := rfl

/-- The gate maps anonymous memory and ELF image pages. Its regions keep their contents on fork. -/
def ParentRegion (r : AddressSpace.Region) : Prop :=
  (r.kind = .privateAnonymous ∨ r.kind = .elfImage) ∧ r.wipeOnFork = false

/-- Predicate on PID 1's address space `⟨0⟩` needed to carry `copyToUser`, `syncFile`, `fork`,
and stack growth across multiple intermediate binds inside a single syscall handler. -/
structure ParentBssValid (k : KernelData) : Prop where
  pid1Space : ∀ t, k.task? pid1 = some t → t.space = ⟨0⟩
  bssMapping : ∀ a, Pid1BssAddress a →
    ∃ sp pm pb, k.space? ⟨0⟩ = some sp ∧ sp.mappingAt? a = some pm ∧
      pm.backing = some pb ∧ pm.kind = .privateAnonymous ∧ pm.permissions.write = true ∧
      pb < k.backing.nextPage ∧
      ∀ q, q ≠ a / BackingStore.pageSize → (sp.pages[q]?).bind (·.backing) ≠ some pb
  allocated : ∀ sp, k.space? ⟨0⟩ = some sp →
    ∀ q p : Nat, (sp.pages[q]?).bind (·.backing) = some p → p < k.backing.nextPage
  unique : ∀ sp, k.space? ⟨0⟩ = some sp →
    ∀ q1 q2 p : Nat, (sp.pages[q1]?).bind (·.backing) = some p →
      (sp.pages[q2]?).bind (·.backing) = some p → q1 = q2
  forkRegions : ∀ sp, k.space? ⟨0⟩ = some sp →
    ∀ p r, sp.regions.get? p = some r → ParentRegion r
  stackUnique : ∀ sp, k.space? ⟨0⟩ = some sp →
    ∃ f r, VM.Owns sp f r ∧ r.kind = .privateAnonymous ∧ r.growsDown = true ∧
      r.wipeOnFork = false ∧ r.locked = false ∧
      (∀ p rg, sp.regions.get? p = some rg → rg.growsDown = true → p = f) ∧
      (∀ q : Nat, f ≤ q → q < f + r.pageCount → (sp.pages[q]?).isSome = true)

namespace ParentBssValid

theorem noFileRegions {k} (v : ParentBssValid k) (sp) (found : k.space? ⟨0⟩ = some sp) :
    ∀ p r, sp.regions.get? p = some r → r.kind.filePage? = none :=
  fun p r h => by
    rcases (v.forkRegions sp found p r h).1 with kind | kind <;> rw [kind] <;> rfl

theorem noWipeOnFork {k} (v : ParentBssValid k) (sp) (found : k.space? ⟨0⟩ = some sp) :
    ∀ p r, sp.regions.get? p = some r → r.wipeOnFork = false :=
  fun p r h => (v.forkRegions sp found p r h).2

theorem mapping_noFile {sp : AddressSpace}
    (hnf : ∀ p r, sp.regions.get? p = some r → r.kind.filePage? = none)
    {q : Nat} {m : AddressSpace.Mapping} (hm : sp.mapping? q = some m) :
    m.kind.filePage? = none := by
  unfold AddressSpace.mapping? at hm
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
  obtain ⟨_, _, ⟨start, r⟩, hreg, rfl⟩ := hm
  have hr := LinuxUserProofs.Memory.Regions.region?_eq_some sp q (start, r) hreg
  have h0 := hnf start r (by simpa [Std.TreeMap.get?_eq_getElem?] using hr.1)
  change (r.kind.advance (q - start)).filePage? = none
  cases hk : r.kind <;> simp [hk, AddressSpace.BackingKind.filePage?, AddressSpace.BackingKind.advance] at h0 ⊢

theorem bssAnon {k : KernelData} (v : ParentBssValid k) :
    ∀ sp a m, k.space? ⟨0⟩ = some sp → Pid1BssAddress a →
      sp.mappingAt? a = some m → m.kind = .privateAnonymous := by
  intro sp a m hsp range hm
  obtain ⟨sp0, pm0, _, hsp0, hmap0, _, hkind0, _, _, _⟩ := v.bssMapping a range
  cases Option.some.inj (hsp0.symm.trans hsp)
  cases Option.some.inj (hmap0.symm.trans hm)
  exact hkind0

theorem of_sameSpace0 {k u : KernelData} (v : ParentBssValid k)
    (hsp : u.space? ⟨0⟩ = k.space? ⟨0⟩)
    (hpid1 : ∀ t, u.task? pid1 = some t → t.space = ⟨0⟩)
    (hcur : k.backing.nextPage ≤ u.backing.nextPage) :
    ParentBssValid u := by
  refine ⟨hpid1, ?_, fun sp found q p hit =>
      Nat.lt_of_lt_of_le (v.allocated sp (hsp ▸ found) q p hit) hcur,
    fun sp found => v.unique sp (hsp ▸ found),
    fun sp found => v.forkRegions sp (hsp ▸ found),
    fun sp found => v.stackUnique sp (hsp ▸ found)⟩
  intro a range
  obtain ⟨sp, pm, pb, found, mapped, back, kind, wr, low, uniq⟩ := v.bssMapping a range
  exact ⟨sp, pm, pb, hsp.trans found, mapped, back, kind, wr, Nat.lt_of_lt_of_le low hcur, uniq⟩

theorem of_bssFrame {k u : KernelData} (v : ParentBssValid k) (f : BssFrame k u)
    (hsp : u.space? ⟨0⟩ = k.space? ⟨0⟩) : ParentBssValid u :=
  v.of_sameSpace0 hsp (fun t ht => by
    have eq := f.pid1Space
    rw [ht, Option.map_some] at eq
    cases h0 : k.task? pid1 with
    | none => rw [h0] at eq; cases eq
    | some t0 =>
      rw [h0, Option.map_some] at eq
      exact (Option.some.inj eq).trans (v.pid1Space t0 h0)) f.cursor

/-- `copyFilePage` on any space preserves `ParentBssValid`. -/
theorem copyFilePage {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (v : ParentBssValid k) (got : k.copyFilePage slot page = some u) : ParentBssValid u := by
  by_cases peer : slot ≠ ⟨0⟩
  · have hsp : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
      unfold KernelData.copyFilePage at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
      exact TwoProcessFrame.modifySpace_peer _ peer _
    have htk : u.tasks = k.tasks := by
      unfold KernelData.copyFilePage at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
      rfl
    have hcur : k.backing.nextPage ≤ u.backing.nextPage := by
      unfold KernelData.copyFilePage at got
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
      obtain ⟨_, _, ⟨_, _⟩, hrep, rfl⟩ := got
      unfold AddressSpace.copyFilePage at hrep
      split at hrep <;> try contradiction
      split at hrep <;> try contradiction
      cases hrep; exact Nat.le_succ _
    exact v.of_sameSpace0 hsp (fun t ht => v.pid1Space t (by simpa only [KernelData.task?, htk] using ht)) hcur
  · have hzero : slot = ⟨0⟩ := Classical.not_not.mp peer
    subst hzero
    unfold KernelData.copyFilePage at got
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
    obtain ⟨spA, hspA, ⟨mp, b1⟩, hrep, rfl⟩ := got
    unfold AddressSpace.copyFilePage at hrep
    split at hrep <;> try contradiction
    rename_i mapping hmap
    split at hrep <;> try contradiction
    rename_i bp fp _ hkindF _
    have hnf := mapping_noFile (v.noFileRegions spA hspA) hmap
    rw [hkindF] at hnf
    simp [AddressSpace.BackingKind.filePage?] at hnf

theorem copyFilePages {k : KernelData} (v : ParentBssValid k) (slot : AddressSpaceId)
    (addr len : Nat) : ParentBssValid (k.copyFilePages slot addr len) := by
  have loop (n page : Nat) (s : KernelData) (vs : ParentBssValid s) :
      ParentBssValid (KernelData.copyFilePages.go slot s page n) := by
    induction n generalizing s page with
    | zero => exact vs
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try exact vs
      split <;> try exact vs
      split <;> try exact vs
      cases got : s.copyFilePage slot page with
      | none => exact ih _ _ vs
      | some nxt => exact ih _ _ (vs.copyFilePage got)
  unfold KernelData.copyFilePages
  split
  · exact v
  · exact loop _ _ k v

private theorem copyFilePage_read_below {k u : KernelData} {slot : AddressSpaceId} {page pb off : Nat}
    (got : k.copyFilePage slot page = some u) (low : pb < k.backing.nextPage)
    (hoff : off < BackingStore.pageSize) : u.backing.read pb off = k.backing.read pb off := by
  unfold KernelData.copyFilePage at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at got
  obtain ⟨sp, _, ⟨m, b⟩, rep, eq⟩ := got
  cases eq
  unfold AddressSpace.copyFilePage at rep
  split at rep <;> try contradiction
  split at rep <;> try contradiction
  rename_i bp _ _ _ _
  simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at rep
  cases rep
  change ((k.backing.allocate 1).2.copyPage bp k.backing.nextPage).read pb off = _
  rw [LinuxUserProofs.Memory.read_copyPage]
  have h : (pb * BackingStore.pageSize + off) / BackingStore.pageSize = pb :=
    LinuxUserProofs.Memory.pageOf_eq_of_lt _ _ hoff
  rw [h, ite_eq_right (Nat.ne_of_lt low)]
  rfl

/-- PID 1's `copyToUser` preserves `ParentBssValid`, `PageStep`, and every BSS byte outside
`[addr, addr + bytes.length)`. -/
theorem copyToUser_parent {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (v : ParentBssValid k) (cur : k.current = some pid1)
    (written : k.copyToUser addr bytes = some u) :
    ParentBssValid u ∧ PageStep k u ∧
      (∀ a, Pid1BssAddress a → (∀ i < bytes.length, a ≠ addr + i) →
        gateByteData u a = gateByteData k a) ∧
      u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.current = k.current ∧
      u.fileSystem = k.fileSystem ∧ u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧
      u.drivers.kvm = k.drivers.kvm ∧ u.pendingExecs = k.pendingExecs ∧ u.hostFacts = k.hostFacts := by
  have hpage : PageStep k u := PageStep.copyToUser written
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, foundTask, spMid, foundSpMid, b', hw, rfl⟩ := written
  have ht : k.task? pid1 = some task := by
    simpa [KernelData.currentTask?, cur] using foundTask
  have tsp : task.space = ⟨0⟩ := v.pid1Space task ht
  rw [tsp] at hpage foundSpMid hw ⊢
  let mid := k.copyFilePages ⟨0⟩ addr bytes.length
  have hmidMeta : mid.tasks = k.tasks ∧ mid.processes = k.processes ∧ mid.current = k.current ∧
      mid.fileSystem = k.fileSystem ∧ mid.openFiles = k.openFiles ∧ mid.sockets = k.sockets ∧
      mid.drivers.kvm = k.drivers.kvm ∧ mid.pendingExecs = k.pendingExecs ∧ mid.hostFacts = k.hostFacts := by
    have go (n page : Nat) (s : KernelData) :
        (KernelData.copyFilePages.go ⟨0⟩ s page n).tasks = s.tasks ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).processes = s.processes ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).current = s.current ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).fileSystem = s.fileSystem ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).openFiles = s.openFiles ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).sockets = s.sockets ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).drivers.kvm = s.drivers.kvm ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).pendingExecs = s.pendingExecs ∧
        (KernelData.copyFilePages.go ⟨0⟩ s page n).hostFacts = s.hostFacts := by
      induction n generalizing s page with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ n ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases got : s.copyFilePage ⟨0⟩ page with
        | none => exact ih _ _
        | some ch =>
          have hch : ch.tasks = s.tasks ∧ ch.processes = s.processes ∧ ch.current = s.current ∧
              ch.fileSystem = s.fileSystem ∧ ch.openFiles = s.openFiles ∧ ch.sockets = s.sockets ∧
              ch.drivers.kvm = s.drivers.kvm ∧ ch.pendingExecs = s.pendingExecs ∧ ch.hostFacts = s.hostFacts := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have r := ih (page + 1) ch
          exact ⟨r.1.trans hch.1, r.2.1.trans hch.2.1, r.2.2.1.trans hch.2.2.1,
            r.2.2.2.1.trans hch.2.2.2.1, r.2.2.2.2.1.trans hch.2.2.2.2.1,
            r.2.2.2.2.2.1.trans hch.2.2.2.2.2.1, r.2.2.2.2.2.2.1.trans hch.2.2.2.2.2.2.1,
            r.2.2.2.2.2.2.2.1.trans hch.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.trans hch.2.2.2.2.2.2.2.2⟩
    unfold mid KernelData.copyFilePages
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact go _ _ k
  have vMid : ParentBssValid mid := v.copyFilePages ⟨0⟩ addr bytes.length
  have hnextEq : b'.nextPage = mid.backing.nextPage := LinuxUserProofs.VM.writeBytes_nextPage hw
  have vOut : ParentBssValid {mid with backing := b'} :=
    vMid.of_sameSpace0 rfl vMid.pid1Space (Nat.le_of_eq hnextEq.symm)
  refine ⟨vOut, hpage, ?_, hmidMeta⟩
  intro a range away
  obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, _, hlow0, huniq0⟩ := v.bssMapping a range
  have hmidRead : ∀ off < BackingStore.pageSize, mid.backing.read pb0 off = k.backing.read pb0 off ∧
      (mid.space? ⟨0⟩).bind (·.mappingAt? a) = some pm0 := by
    have hgo (n page : Nat) (s : KernelData) (vs : ParentBssValid s)
        (hsMap : (s.space? ⟨0⟩).bind (·.mappingAt? a) = some pm0)
        (hlo : pb0 < s.backing.nextPage)
        (hread : ∀ off < BackingStore.pageSize, s.backing.read pb0 off = k.backing.read pb0 off) :
        ∀ off < BackingStore.pageSize,
          (KernelData.copyFilePages.go ⟨0⟩ s page n).backing.read pb0 off = k.backing.read pb0 off ∧
          ((KernelData.copyFilePages.go ⟨0⟩ s page n).space? ⟨0⟩).bind (·.mappingAt? a) = some pm0 := by
      induction n generalizing s page with
      | zero => exact fun off hoff => ⟨hread off hoff, hsMap⟩
      | succ n ih =>
        intro off hoff
        simp only [KernelData.copyFilePages.go]
        split <;> try exact ⟨hread off hoff, hsMap⟩
        split <;> try exact ⟨hread off hoff, hsMap⟩
        split <;> try exact ⟨hread off hoff, hsMap⟩
        cases got : s.copyFilePage ⟨0⟩ page with
        | none => exact ih _ _ vs hsMap hlo hread off hoff
        | some ch =>
          have hchR : ∀ o < BackingStore.pageSize, ch.backing.read pb0 o = k.backing.read pb0 o :=
            fun o ho => (copyFilePage_read_below got hlo ho).trans (hread o ho)
          have hchLo : pb0 < ch.backing.nextPage := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, hrep, rfl⟩ := got
            unfold AddressSpace.copyFilePage at hrep
            split at hrep <;> try contradiction
            split at hrep <;> try contradiction
            cases hrep; exact Nat.lt_succ_of_lt hlo
          have hchMap : (ch.space? ⟨0⟩).bind (·.mappingAt? a) = some pm0 := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨spA, hspA, ⟨_, _⟩, hrep, rfl⟩ := got
            unfold AddressSpace.copyFilePage at hrep
            split at hrep <;> try contradiction
            rename_i mapping hmp
            split at hrep <;> try contradiction
            rename_i bp fp _ hkF _
            cases hrep
            rw [hspA, Option.bind_some] at hsMap
            have hnePg : a / BackingStore.pageSize ≠ page := by
              intro eq
              unfold AddressSpace.mappingAt? at hsMap
              rw [eq, hmp] at hsMap
              cases Option.some.inj hsMap
              rw [hkind0] at hkF; cases hkF
            have hspA' : s.spaces[(⟨0⟩ : AddressSpaceId)]? = some spA := hspA
            simp only [KernelData.space?, KernelData.modifySpace, Std.TreeMap.get?_eq_getElem?,
              Std.TreeMap.getElem?_modify_self, hspA', Option.map_some, Option.bind_some,
              AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
              AddressSpace.region?, Std.TreeMap.getElem?_modify]
            rw [ite_eq_right (by simpa using Ne.symm hnePg)]
            exact hsMap
          exact ih (page + 1) ch (vs.copyFilePage got) hchMap hchLo hchR off hoff
    unfold mid KernelData.copyFilePages
    split
    · exact fun off _ => ⟨rfl, by rw [hsp0, Option.bind_some, hmap0]⟩
    · exact hgo _ _ k v (by rw [hsp0, Option.bind_some, hmap0]) hlow0 (fun _ _ => rfl)
  have htMid : mid.task? pid1 = some task := by simpa only [KernelData.task?, hmidMeta.1] using ht
  have foundSpMid' : mid.space? ⟨0⟩ = some spMid := by
    unfold KernelData.currentSpace? KernelData.currentTask? at foundSpMid
    rw [hmidMeta.2.2.1, cur, Option.bind_some, htMid, Option.bind_some, tsp] at foundSpMid
    exact foundSpMid
  have hmapM : spMid.mappingAt? a = some pm0 := by
    have := (hmidRead 0 (by decide)).2
    rw [foundSpMid', Option.bind_some] at this
    exact this
  obtain ⟨spM', pmM', pbM', hspM', hmapM', hbackM', _, _, _, huniqM'⟩ := vMid.bssMapping a range
  cases Option.some.inj (foundSpMid'.symm.trans hspM')
  cases Option.some.inj (hmapM.symm.trans hmapM')
  cases Option.some.inj (hback0.symm.trans hbackM')
  have hlocA : LinuxUserProofs.Memory.location spMid a = some (pb0, a % BackingStore.pageSize) :=
    LinuxUserProofs.Memory.location_of_mapping spMid a pm0 pb0 hmapM hback0
  have hbyte : LinuxUserProofs.Memory.byte spMid b' a =
      LinuxUserProofs.Memory.byte spMid mid.backing a := by
    apply VM.byte_writeBytes_other hw
    intro i hi place hlocX hlocEq
    rw [hlocA] at hlocEq
    obtain rfl : place = (pb0, a % BackingStore.pageSize) := (Option.some.inj hlocEq).symm
    have hne : a ≠ addr + i := away i hi
    unfold LinuxUserProofs.Memory.location AddressSpace.resolve at hlocX
    cases hmX : spMid.mappingAt? (addr + i) with
    | none => simp [hmX] at hlocX
    | some mX =>
      cases hbX : mX.backing with
      | none => simp [hmX, hbX] at hlocX
      | some bpX =>
        simp only [hmX, hbX, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hlocX
        obtain ⟨rfl, hmod⟩ := hlocX
        by_cases hdiv : (addr + i) / BackingStore.pageSize = a / BackingStore.pageSize
        · have : addr + i = a := by unfold BackingStore.pageSize at hdiv hmod; omega
          exact hne this.symm
        · unfold AddressSpace.mappingAt? AddressSpace.mapping? at hmX
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmX
          obtain ⟨dX, hdX, ⟨_, _, _, rfl⟩⟩ := hmX
          have hdX' : spMid.pages[(addr + i) / BackingStore.pageSize]? = some dX := by
            simpa [Std.TreeMap.get?_eq_getElem?] using hdX
          exact huniqM' _ hdiv (by rw [hdX']; exact hbX)
  have huser : AddressSpace.isUserAddress a = true :=
    decide_eq_true (show a < 2^47 - 4096 by unfold Pid1BssAddress at range; omega)
  have hreadB : b'.read pb0 (a % BackingStore.pageSize) =
      k.backing.read pb0 (a % BackingStore.pageSize) := by
    have h1 : b'.read pb0 (a % BackingStore.pageSize) = mid.backing.read pb0 (a % BackingStore.pageSize) := by
      simpa [LinuxUserProofs.Memory.byte, hlocA] using hbyte
    exact h1.trans (hmidRead (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide))).1
  have htOut : ({mid with backing := b'} : KernelData).task? pid1 = some task := htMid
  have hspOut : ({mid with backing := b'} : KernelData).space? ⟨0⟩ = some spMid := foundSpMid'
  change gateByteData {mid with backing := b'} a = gateByteData k a
  unfold gateByteData
  simp only [bind, Option.bind, ht, htOut, tsp, hsp0, hspOut, huser, ite_true]
  by_cases ok : pm0.permissions.allows .read = true
  · simp only [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
      hmap0, hmapM, hback0, Option.map_some, ok, ite_true]
    exact congrArg some hreadB
  · simp [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
      hmap0, hmapM, hback0, Option.map_some, ok]

end ParentBssValid

/-! ## `BssStep` for file operations (`fillHoles`, `syncFile`, `writeFile`, `truncateFile`) -/

private theorem fileSystem_pages_mem {fs : FileSystem} {p : Nat} :
    p ∈ fs.pages ↔ ∃ id contents, fs.contents.get? id = some contents ∧ p ∈ contents.pages := by
  unfold FileSystem.pages
  simp only [List.mem_flatMap, Std.TreeMap.get?_eq_getElem?]
  constructor
  · rintro ⟨⟨id, c⟩, hc, hp⟩
    exact ⟨id, c, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hc, hp⟩
  · rintro ⟨id, c, hc, hp⟩
    exact ⟨⟨id, c⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hc, hp⟩

private theorem fileContents_pages_mem {size : Nat} {pages : Std.TreeMap Nat BackingStore.PageId compare}
    {p : Nat} :
    p ∈ (FileContents.known size pages).pages ↔ ∃ idx, pages.get? idx = some p := by
  unfold FileContents.pages
  simp only [List.mem_map, Std.TreeMap.get?_eq_getElem?]
  constructor
  · rintro ⟨⟨idx, q⟩, hq, rfl⟩
    exact ⟨idx, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq⟩
  · rintro ⟨idx, hq⟩
    exact ⟨⟨idx, p⟩, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hq, rfl⟩

namespace BssStep

theorem fillHoles (k : KernelData) (file : FileId) (indices : List Nat) :
    BssStep k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => BssStep k u) _ _ (.refl k)
  intro u prior idx _
  dsimp only
  cases hc : u.fileSystem.contents.get? file with
  | none => exact prior
  | some contents =>
    cases contents with
    | unknown _ => exact prior
    | known size pages =>
      dsimp only
      split
      · exact prior
      · refine prior.trans (fun alloc => ?_)
        refine BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl ?_ ?_
        · intro pb prot off hoff
          exact VM.read_clearPages_outside {u.backing with nextPage := u.backing.nextPage + 1}
            u.backing.nextPage 1 pb off hoff (by have := prot.2.1; omega)
        · refine ⟨Nat.le_succ _, fun _ t h => ⟨t, h, rfl⟩, ?_,
            fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩,
            fun addr _ page => .inl ⟨addr, page⟩⟩
          intro p mem
          rw [fileSystem_pages_mem] at mem
          obtain ⟨id, cont, hcont, hp⟩ := mem
          simp only [KernelData.allocate, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hcont
          split at hcont
          · cases hcont
            rw [fileContents_pages_mem] at hp
            obtain ⟨j, hj⟩ := hp
            simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hj
            split at hj
            · cases hj
              exact .inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
            · exact .inl (fileSystem_pages_mem.mpr ⟨file, .known size pages, hc,
                fileContents_pages_mem.mpr ⟨j, by simpa [Std.TreeMap.get?_eq_getElem?] using hj⟩⟩)
          · exact .inl (fileSystem_pages_mem.mpr ⟨id, cont,
              by simpa [Std.TreeMap.get?_eq_getElem?] using hcont, hp⟩)

theorem fillHoles_meta (k : KernelData) (file : FileId) (indices : List Nat) :
    (k.fillHoles file indices).spaces = k.spaces ∧
    (k.fillHoles file indices).tasks = k.tasks ∧
    (k.fillHoles file indices).processes = k.processes ∧
    (k.fillHoles file indices).openFiles = k.openFiles ∧
    (k.fillHoles file indices).sockets = k.sockets ∧
    (k.fillHoles file indices).drivers.kvm = k.drivers.kvm ∧
    (k.fillHoles file indices).pendingExecs = k.pendingExecs := by
  unfold KernelData.fillHoles
  suffices h : ∀ (l : List Nat) (s : KernelData),
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).spaces = s.spaces ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).tasks = s.tasks ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).processes = s.processes ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).openFiles = s.openFiles ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).sockets = s.sockets ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).drivers.kvm = s.drivers.kvm ∧
      (l.foldl (init := s) fun s index =>
        match s.fileSystem.contents.get? file with
        | some (.known size pages) =>
          if BackingStore.pageCount size ≤ index || (pages.get? index).isSome then s else
          let (page, s) := s.allocate 1
          { s with
            backing := s.backing.clearPages page 1
            fileSystem := { s.fileSystem with
              contents := s.fileSystem.contents.insert file (.known size (pages.insert index page)) } }
        | _ => s).pendingExecs = s.pendingExecs from h indices k
  intro l
  induction l with
  | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons idx rest ih =>
    intro s
    simp only [List.foldl_cons]
    cases s.fileSystem.contents.get? file with
    | none => exact ih s
    | some c => cases c with
      | unknown _ => exact ih s
      | known _ _ => dsimp only; split <;> exact ih _

theorem syncFile_step (k : KernelData) (file : FileId) (v : ParentBssValid k) :
    BssStep k (k.syncFile file) ∧ (PageAlloc k → ParentBssValid (k.syncFile file)) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · exact ⟨.refl k, fun _ => v⟩
  · have hfh := fillHoles k file
      (k.spaces.foldl (init := []) fun indices _ space =>
        space.mappings.foldl (init := indices) fun indices _ mapping =>
          match mapping.kind.filePage? with
          | some page => if page.file == file then page.index :: indices else indices
          | none => indices)
    have hfm := fillHoles_meta k file
      (k.spaces.foldl (init := []) fun indices _ space =>
        space.mappings.foldl (init := indices) fun indices _ mapping =>
          match mapping.kind.filePage? with
          | some page => if page.file == file then page.index :: indices else indices
          | none => indices)
    generalize hmidDef : k.fillHoles file _ = mid at hfh hfm ⊢
    cases hc : mid.fileSystem.contents.get? file with
    | none =>
      refine ⟨hfh, fun alloc => v.of_bssFrame (hfh alloc) (by simp only [KernelData.space?, hfm.1])⟩
    | some contents =>
      cases contents with
      | unknown _ =>
        refine ⟨hfh, fun alloc => v.of_bssFrame (hfh alloc) (by simp only [KernelData.space?, hfm.1])⟩
      | known size pages =>
        dsimp only
        let mapFn : AddressSpaceId → AddressSpace → AddressSpace := fun _ space =>
          { space with
            pages := space.pages.map fun index data =>
              match (space.mapping? index).map AddressSpace.Mapping.kind with
              | some (.privateFile page) =>
                if page.file != file then data
                else if BackingStore.pageCount size ≤ page.index then
                  { backing := none, fileState := .file }
                else if data.fileState == .copy then data
                else { backing := pages.get? page.index, fileState := .file }
              | some (.sharedFile page _) =>
                if page.file != file then data
                else if BackingStore.pageCount size ≤ page.index then { data with backing := none }
                else { data with backing := pages.get? page.index }
              | _ => data }
        let out : KernelData := { mid with spaces := mid.spaces.map mapFn }
        have hstep : BssStep mid out := by
          intro allocMid
          have hanonMid : ∀ sp a m, mid.space? ⟨0⟩ = some sp → Pid1BssAddress a →
              sp.mappingAt? a = some m → m.kind = .privateAnonymous := by
            intro sp a m hsp range hm
            exact v.bssAnon sp a m (by simpa only [KernelData.space?, hfm.1] using hsp) range hm
          have hmap0 (a : Nat) (range : Pid1BssAddress a) :
              (out.space? ⟨0⟩).bind (·.mappingAt? a) = (mid.space? ⟨0⟩).bind (·.mappingAt? a) := by
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
            cases hsp : mid.spaces[(⟨0⟩ : AddressSpaceId)]? with
            | none => rfl
            | some sp =>
              simp only [Option.map_some, Option.bind_some]
              unfold AddressSpace.mappingAt? AddressSpace.mapping?
              change ((mapFn ⟨0⟩ sp).pages.get? (a / BackingStore.pageSize)).bind _ = _
              simp only [mapFn, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
              cases hq : sp.pages[a / BackingStore.pageSize]? with
              | none => rfl
              | some d =>
                simp only [Option.map_some, Option.bind_some]
                cases hr : sp.region? (a / BackingStore.pageSize) with
                | none =>
                  simp only [AddressSpace.region?] at hr ⊢
                  simp [hr]
                | some rg =>
                  have hkind : rg.2.kind = .privateAnonymous := by
                    have hm : sp.mappingAt? a = some (rg.2.mapping (a / BackingStore.pageSize - rg.1) d) := by
                      unfold AddressSpace.mappingAt? AddressSpace.mapping?
                      simp [hq, hr, Std.TreeMap.get?_eq_getElem?]
                    have hk := hanonMid sp a _ hsp range hm
                    unfold AddressSpace.Region.mapping at hk
                    cases hk' : rg.2.kind <;> rw [hk'] at hk <;>
                      simp [AddressSpace.BackingKind.advance] at hk ⊢
                  have hmk : (sp.mapping? (a / BackingStore.pageSize)).map AddressSpace.Mapping.kind =
                      some .privateAnonymous := by
                    unfold AddressSpace.mapping? AddressSpace.Region.mapping
                    simp [hq, hr, hkind, AddressSpace.BackingKind.advance, Std.TreeMap.get?_eq_getElem?]
                  rw [hmk]
                  simp only [AddressSpace.region?] at hr ⊢
                  simp [hr]
          refine BssFrame.of_pageFrame allocMid hmap0 rfl (fun _ _ _ _ => rfl) ?_
          refine ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
          · intro id sp' found q p hit
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
            obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
            simp only [mapFn, Std.TreeMap.getElem?_map] at hit
            cases hq : sp.pages[q]? with
            | none => simp [hq] at hit
            | some d =>
              simp only [hq, Option.map_some, Option.bind_some] at hit
              cases hmk : (sp.mapping? q).map AddressSpace.Mapping.kind with
              | none =>
                simp only [hmk] at hit
                exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
              | some kd =>
                cases kd with
                | privateAnonymous | sharedAnonymous | elfImage | other =>
                  simp only [hmk] at hit
                  exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                | privateFile pg =>
                  simp only [hmk] at hit
                  split at hit
                  · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                  · split at hit
                    · cases hit
                    · split at hit
                      · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                      · exact .inr (.inl (fileSystem_pages_mem.mpr
                          ⟨file, .known size pages, hc, fileContents_pages_mem.mpr ⟨pg.index, hit⟩⟩))
                | sharedFile pg _ =>
                  simp only [hmk] at hit
                  split at hit
                  · exact .inl ⟨sp, q, hsp, by rw [hq]; exact hit⟩
                  · split at hit
                    · cases hit
                    · exact .inr (.inl (fileSystem_pages_mem.mpr
                        ⟨file, .known size pages, hc, fileContents_pages_mem.mpr ⟨pg.index, hit⟩⟩))
          · rintro addr pb ⟨sp', m, hsp', hm', hback', hkind', hwr'⟩
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at hsp'
            obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hsp'
            unfold AddressSpace.mappingAt? AddressSpace.mapping? at hm'
            simp only [mapFn, AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map,
              Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm'
            obtain ⟨d', hd', ⟨start, rg⟩, hrg, rfl⟩ := hm'
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hd'
            have hrgk : rg.kind = .privateAnonymous := by
              unfold AddressSpace.Region.mapping at hkind'
              dsimp only at hkind'
              cases hk : rg.kind <;> rw [hk] at hkind' <;> simp [AddressSpace.BackingKind.advance] at hkind' ⊢
            have hreg : sp.region? (addr / BackingStore.pageSize) = some (start, rg) := by
              unfold AddressSpace.region?; exact hrg
            have hmk : (sp.mapping? (addr / BackingStore.pageSize)).map AddressSpace.Mapping.kind =
                some .privateAnonymous := by
              unfold AddressSpace.mapping? AddressSpace.Region.mapping
              simp [hd, hreg, hrgk, AddressSpace.BackingKind.advance, Std.TreeMap.get?_eq_getElem?]
            simp only [hmk] at hback'
            refine .inl ⟨addr, sp, rg.mapping (addr / BackingStore.pageSize - start) d, hsp, ?_, hback', hkind', hwr'⟩
            unfold AddressSpace.mappingAt? AddressSpace.mapping?
            simp [hd, hreg, Std.TreeMap.get?_eq_getElem?]
        refine ⟨hfh.trans hstep, fun alloc => ?_⟩
        have hfb := hfh alloc
        have allocMid : PageAlloc mid := hfb.allocKept
        have vMid : ParentBssValid mid :=
          v.of_sameSpace0 (by simp only [KernelData.space?, hfm.1])
            (fun t ht => v.pid1Space t (by simpa only [KernelData.task?, hfm.2.1] using ht))
            hfb.cursor
        have hpageSame : ∀ (sp : AddressSpace) (_ : mid.space? ⟨0⟩ = some sp) (q : Nat),
            (mapFn ⟨0⟩ sp).pages[q]? = sp.pages[q]? := by
          intro sp hsp q
          simp only [mapFn, Std.TreeMap.getElem?_map]
          cases hqd : sp.pages[q]? with
          | none => rfl
          | some d =>
            simp only [Option.map_some]
            cases hm : sp.mapping? q with
            | none => simp [hm]
            | some m =>
              have hnf := ParentBssValid.mapping_noFile (vMid.noFileRegions sp hsp) hm
              simp only [hm, Option.map_some]
              cases hk : m.kind <;> simp [hk, AddressSpace.BackingKind.filePage?] at hnf ⊢
        refine ⟨vMid.pid1Space, ?_, ?_, ?_, ?_, ?_⟩
        · intro a range
          obtain ⟨sp, pm, pb, hsp, hmap, hback, hkind, hwr, hlow, huniq⟩ := vMid.bssMapping a range
          have hsp' : out.space? ⟨0⟩ = some (mapFn ⟨0⟩ sp) := by
            simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
            have : mid.spaces[(⟨0⟩ : AddressSpaceId)]? = some sp := hsp
            rw [this]; rfl
          have hmap' : (mapFn ⟨0⟩ sp).mappingAt? a = some pm := by
            have eq := (hstep allocMid).bssMap a range
            rw [hsp', hsp, Option.bind_some, Option.bind_some, hmap] at eq
            exact eq
          refine ⟨mapFn ⟨0⟩ sp, pm, pb, hsp', hmap', hback, hkind, hwr, hlow, ?_⟩
          intro q hq hit
          rw [hpageSame sp hsp q] at hit
          exact huniq q hq hit
        · intro sp' found q p hit
          simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
          obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
          change ((mapFn ⟨0⟩ sp).pages[q]?).bind (·.backing) = some p at hit
          rw [hpageSame sp hsp q] at hit
          exact vMid.allocated sp hsp q p hit
        · intro sp' found q1 q2 p hit1 hit2
          simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
          obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
          change ((mapFn ⟨0⟩ sp).pages[q1]?).bind (·.backing) = some p at hit1
          change ((mapFn ⟨0⟩ sp).pages[q2]?).bind (·.backing) = some p at hit2
          rw [hpageSame sp hsp q1] at hit1
          rw [hpageSame sp hsp q2] at hit2
          exact vMid.unique sp hsp q1 q2 p hit1 hit2
        · intro sp' found p r hr
          simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
          obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
          exact vMid.forkRegions sp hsp p r hr
        · intro sp' found
          simp only [out, KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at found
          obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨f, r, hown, hkind, hdown, hwipe, hlock, huniq, hdom⟩ := vMid.stackUnique sp hsp
          refine ⟨f, r, hown, hkind, hdown, hwipe, hlock, huniq, fun q hlo hhi => ?_⟩
          change (mapFn ⟨0⟩ sp).pages[q]?.isSome = true
          rw [hpageSame sp hsp q]
          exact hdom q hlo hhi

theorem syncFile_meta (k : KernelData) (file : FileId) :
    (k.syncFile file).tasks = k.tasks ∧
    (k.syncFile file).processes = k.processes ∧
    (k.syncFile file).openFiles = k.openFiles ∧
    (k.syncFile file).sockets = k.sockets ∧
    (k.syncFile file).drivers.kvm = k.drivers.kvm ∧
    (k.syncFile file).pendingExecs = k.pendingExecs := by
  unfold KernelData.syncFile
  dsimp only
  generalize k.spaces.foldl (init := []) (fun indices _ space =>
    space.mappings.foldl (init := indices) fun indices _ mapping =>
      match mapping.kind.filePage? with
      | some page => if page.file == file then page.index :: indices else indices
      | none => indices) = l
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hfm := fillHoles_meta k file l
    cases (k.fillHoles file l).fileSystem.contents.get? file with
    | none => exact hfm.2
    | some c => cases c with
      | unknown _ => exact hfm.2
      | known _ _ => exact hfm.2

private theorem keepPages_mem {pages : Std.TreeMap Nat BackingStore.PageId compare} {count idx p}
    (h : ((privconst% LinuxUser.FileSystem.Operations LinuxUser.keepPages) pages count).get? idx = some p) :
    pages.get? idx = some p := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.FileSystem.Operations `LinuxUser.keepPages))))
  intro h
  have hsub : ∀ (kept : Std.TreeMap Nat BackingStore.PageId compare),
      (∀ i q, kept.get? i = some q → pages.get? i = some q) →
      ∀ (l : List (Nat × BackingStore.PageId)),
        (∀ x ∈ l, pages.get? x.1 = some x.2) →
        ∀ i q, (l.foldl (init := kept) fun acc (index, page) =>
          if index < count then acc.insert index page else acc).get? i = some q →
        pages.get? i = some q := by
    intro kept hkept l hl
    induction l generalizing kept with
    | nil => exact hkept
    | cons x rest ih =>
      rcases x with ⟨k0, v0⟩
      rw [List.foldl_cons]
      refine ih _ (fun i q hi => ?_) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      dsimp only at hi
      by_cases hlt : k0 < count
      · rw [if_pos hlt] at hi
        simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hi
        split at hi
        · rename_i eq
          have hk : k0 = i := Nat.compare_eq_eq.mp eq
          subst hk; cases hi
          exact hl (k0, v0) List.mem_cons_self
        · exact hkept i q (by simpa [Std.TreeMap.get?_eq_getElem?] using hi)
      · rw [if_neg hlt] at hi
        exact hkept i q hi
  exact hsub {} (fun _ _ h0 => by cases h0) pages.toList
    (fun x hx => by
      simpa [Std.TreeMap.get?_eq_getElem?] using Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hx)
    idx p h

theorem truncateFileContents_step (k : KernelData) (file : FileId) (size : Nat)
    (v : ParentBssValid k) :
    BssStep k (k.truncateFileContents file size) ∧
      (PageAlloc k → ParentBssValid (k.truncateFileContents file size)) := by
  unfold KernelData.truncateFileContents
  cases hc : k.fileSystem.contents.get? file with
  | none => exact ⟨.refl k, fun _ => v⟩
  | some contents =>
    dsimp only
    let mid : KernelData :=
      { k with
        backing := (contents.truncate k.backing size).1
        fileSystem := k.fileSystem.setContents file (contents.truncate k.backing size).2 }
    have hmid : BssStep k mid ∧ ParentBssValid mid := by
      have hsub : ∀ p ∈ mid.fileSystem.pages, p ∈ k.fileSystem.pages := by
        intro p mem
        rw [fileSystem_pages_mem] at mem
        obtain ⟨id, c, hgot, hp⟩ := mem
        simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
          Std.TreeMap.getElem?_insert] at hgot
        split at hgot
        · cases hgot
          cases contents with
          | unknown _ =>
            dsimp only [FileContents.truncate] at hp
            split at hp <;> simp [FileContents.pages] at hp
          | known oldSize pages =>
            dsimp only [FileContents.truncate] at hp
            split at hp
            · exact fileSystem_pages_mem.mpr ⟨file, .known oldSize pages, hc, hp⟩
            · dsimp only at hp
              rw [fileContents_pages_mem] at hp
              obtain ⟨idx, hidx⟩ := hp
              exact fileSystem_pages_mem.mpr ⟨file, .known oldSize pages, hc,
                fileContents_pages_mem.mpr ⟨idx, keepPages_mem hidx⟩⟩
        · exact fileSystem_pages_mem.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩
      have hnext : mid.backing.nextPage = k.backing.nextPage := by
        cases contents with
        | unknown _ => simp [mid, FileContents.truncate]; split <;> rfl
        | known oldSize pages =>
          simp only [mid, FileContents.truncate]
          split
          · rfl
          · dsimp only
            split
            · rfl
            · split
              · rfl
              · rename_i pg _
                suffices ∀ (l : List Nat) (b : BackingStore),
                    (l.foldl (fun b o => b.write pg (size % BackingStore.pageSize + o) 0) b).nextPage = b.nextPage from
                  this _ k.backing
                intro l
                induction l with
                | nil => intro _; rfl
                | cons _ _ ih => intro b; rw [List.foldl_cons, ih]; rfl
      have hread : ∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize,
          mid.backing.read pb off = k.backing.read pb off := by
        intro pb prot off hoff
        cases contents with
        | unknown _ => simp [mid, FileContents.truncate]; split <;> rfl
        | known oldSize pages =>
          simp only [mid, FileContents.truncate]
          split
          · rfl
          · dsimp only
            split
            · rfl
            · split
              · rfl
              · rename_i pg hpg
                have hne : pg ≠ pb := by
                  intro eq; subst eq
                  exact prot.2.2.1 (fileSystem_pages_mem.mpr ⟨file, .known oldSize pages, hc,
                    fileContents_pages_mem.mpr ⟨size / BackingStore.pageSize, keepPages_mem hpg⟩⟩)
                suffices ∀ (l : List Nat),
                    (∀ o ∈ l, size % BackingStore.pageSize + o < BackingStore.pageSize) →
                    ∀ (b : BackingStore),
                    (l.foldl (fun b o => b.write pg (size % BackingStore.pageSize + o) 0) b).read pb off =
                      b.read pb off from
                  this _ (fun o ho => by
                    rw [List.mem_range] at ho
                    have := Nat.mod_lt size (show 0 < BackingStore.pageSize by decide)
                    omega) k.backing
                intro l hl
                induction l with
                | nil => intro _; rfl
                | cons o rest ih =>
                  intro b
                  rw [List.foldl_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                  have hlt := hl o List.mem_cons_self
                  simpa [hne] using LinuxUserProofs.Memory.read_write b pg
                    (size % BackingStore.pageSize + o) pb off 0 hlt hoff
      refine ⟨fun alloc => BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl hread
        ⟨Nat.le_of_eq hnext.symm, fun _ t h => ⟨t, h, rfl⟩, fun p mem => .inl (hsub p mem),
          fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩, fun addr _ page => .inl ⟨addr, page⟩⟩,
        v.of_sameSpace0 rfl v.pid1Space (Nat.le_of_eq hnext.symm)⟩
    have hsync := syncFile_step mid file hmid.2
    exact ⟨hmid.1.trans hsync.1, fun alloc => hsync.2 (hmid.1 alloc).allocKept⟩

theorem writeFile_step (k : KernelData) (file : FileId) (pos : Nat) (bytes : List UInt8)
    (v : ParentBssValid k) :
    BssStep k (k.writeFile file pos bytes) ∧
      (PageAlloc k → ParentBssValid (k.writeFile file pos bytes)) := by
  unfold KernelData.writeFile
  split
  · exact ⟨.refl k, fun _ => v⟩
  · cases hc : k.fileSystem.contents.get? file with
    | none => exact ⟨.refl k, fun _ => v⟩
    | some contents =>
      cases contents with
      | unknown size =>
        dsimp only
        let newCont : FileContents := .unknown (size.map (max · (pos + bytes.length)))
        let mid : KernelData := { k with fileSystem := k.fileSystem.setContents file newCont }
        have hsub : ∀ p ∈ mid.fileSystem.pages, p ∈ k.fileSystem.pages := by
          intro p mem
          rw [fileSystem_pages_mem] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot; simp [newCont, FileContents.pages] at hp
          · exact fileSystem_pages_mem.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩
        refine ⟨fun alloc => BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl)
          ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun p mem => .inl (hsub p mem),
            fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩,
            fun addr _ page => .inl ⟨addr, page⟩⟩,
          fun _ => v.of_sameSpace0 rfl v.pid1Space (Nat.le_refl _)⟩
      | known size pages =>
        dsimp only
        let stepFn : BackingStore × Std.TreeMap Nat BackingStore.PageId compare →
            UInt8 × Nat → BackingStore × Std.TreeMap Nat BackingStore.PageId compare :=
          fun (backing, pgs) (byte, offset) =>
            let location := pos + offset
            let index := location / BackingStore.pageSize
            let pageOffset := location % BackingStore.pageSize
            match pgs.get? index with
            | some page => (backing.write page pageOffset byte, pgs)
            | none =>
              let (page, backing) := backing.allocate 1
              let backing := (backing.clearPages page 1).write page pageOffset byte
              (backing, pgs.insert index page)
        let Inv (st : BackingStore × Std.TreeMap Nat BackingStore.PageId compare) : Prop :=
          k.backing.nextPage ≤ st.1.nextPage ∧
          (∀ pb, ProtectedPage k pb → ∀ off < BackingStore.pageSize, st.1.read pb off = k.backing.read pb off) ∧
          (∀ idx p, st.2.get? idx = some p →
            p ∈ k.fileSystem.pages ∨ (k.backing.nextPage ≤ p ∧ p < st.1.nextPage))
        have hInv0 : Inv (k.backing, pages) :=
          ⟨Nat.le_refl _, fun _ _ _ _ => rfl, fun idx p hp =>
            .inl (fileSystem_pages_mem.mpr ⟨file, .known size pages, hc, fileContents_pages_mem.mpr ⟨idx, hp⟩⟩)⟩
        have hInvStep : ∀ st item, Inv st → Inv (stepFn st item) := by
          rintro ⟨b, pgs⟩ ⟨byte, offset⟩ ⟨hle, hread, hpgs⟩
          dsimp only [stepFn]
          have hmod : (pos + offset) % BackingStore.pageSize < BackingStore.pageSize :=
            Nat.mod_lt _ (by decide)
          cases hgot : pgs.get? ((pos + offset) / BackingStore.pageSize) with
          | some pg =>
            refine ⟨hle, ?_, hpgs⟩
            intro pb prot off hoff
            have hne : pg ≠ pb := by
              intro eq; subst eq
              rcases hpgs _ _ hgot with mem | ⟨ge, _⟩
              · exact prot.2.2.1 mem
              · exact Nat.not_le_of_lt prot.2.1 ge
            have hw := LinuxUserProofs.Memory.read_write b pg
              ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
            simpa [hne] using hw.trans (by simp [hne]; exact hread pb prot off hoff)
          | none =>
            refine ⟨Nat.le_trans hle (Nat.le_succ _), ?_, ?_⟩
            · intro pb prot off hoff
              have hlt : pb < b.nextPage := Nat.lt_of_lt_of_le prot.2.1 hle
              have hne : b.nextPage ≠ pb := Nat.ne_of_gt hlt
              have hw := LinuxUserProofs.Memory.read_write
                ((b.allocate 1).2.clearPages b.nextPage 1) b.nextPage
                ((pos + offset) % BackingStore.pageSize) pb off byte hmod hoff
              have hw' : (((b.allocate 1).2.clearPages b.nextPage 1).write b.nextPage
                  ((pos + offset) % BackingStore.pageSize) byte).read pb off =
                  ((b.allocate 1).2.clearPages b.nextPage 1).read pb off := by
                simpa [hne] using hw
              have hclr := VM.read_clearPages_outside (b.allocate 1).2 b.nextPage 1 pb off hoff (by omega)
              exact hw'.trans (hclr.trans (hread pb prot off hoff))
            · intro idx p hp
              simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at hp
              split at hp
              · cases hp
                exact .inr ⟨hle, Nat.lt_succ_self _⟩
              · rcases hpgs idx p (by simpa [Std.TreeMap.get?_eq_getElem?] using hp) with mem | ⟨lo, hi⟩
                · exact .inl mem
                · exact .inr ⟨lo, Nat.lt_succ_of_lt hi⟩
        have hres : Inv (bytes.zipIdx.foldl stepFn (k.backing, pages)) :=
          List.foldlRecOn _ _ hInv0 (fun st h item _ => hInvStep st item h)
        let res := bytes.zipIdx.foldl stepFn (k.backing, pages)
        let mid : KernelData := { k with
          backing := res.1
          fileSystem := k.fileSystem.setContents file (.known (max size (pos + bytes.length)) res.2) }
        have hmidBss : BssStep k mid := by
          intro alloc
          refine BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl hres.2.1
            ⟨hres.1, fun _ t h => ⟨t, h, rfl⟩, ?_,
              fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩,
              fun addr _ page => .inl ⟨addr, page⟩⟩
          intro p mem
          rw [fileSystem_pages_mem] at mem
          obtain ⟨id, c, hgot, hp⟩ := mem
          simp only [mid, FileSystem.setContents, Std.TreeMap.get?_eq_getElem?,
            Std.TreeMap.getElem?_insert] at hgot
          split at hgot
          · cases hgot
            rw [fileContents_pages_mem] at hp
            obtain ⟨idx, hidx⟩ := hp
            exact hres.2.2 idx p hidx
          · exact .inl (fileSystem_pages_mem.mpr ⟨id, c, by simpa [Std.TreeMap.get?_eq_getElem?] using hgot, hp⟩)
        have vMid : ParentBssValid mid := v.of_sameSpace0 rfl v.pid1Space hres.1
        have hsync := syncFile_step mid file vMid
        exact ⟨hmidBss.trans hsync.1, fun alloc => hsync.2 (hmidBss alloc).allocKept⟩

end BssStep

/-! ## `PrefixData` and `AvoidRel` -/

def EmptyFilters (k : KernelData) : Prop :=
  ∀ tid t, k.task? tid = some t → t.seccompFilters = []

def NoRseqData (k : KernelData) : Prop :=
  ∀ tid t, k.task? tid = some t → t.rseq = none

def NoExecPhase (k : KernelData) : Prop :=
  ∀ tid t, k.task? tid = some t → t.phase ≠ .exec

def NoStarting (k : KernelData) : Prop :=
  ∀ tid t ctx addr, k.task? tid = some t → t.phase ≠ .starting ctx addr

def Pid1TaskSettled (k : KernelData) : Prop :=
  ∀ t, k.task? pid1 = some t → Pid1Settled t

/-- Bundled kernel-level invariants carried along every prefix of an `Invariant` trace. -/
structure PrefixData (k : KernelData) : Prop where
  peerPages : peerPages k
  defaultActions : Files.defaultActions k
  seccomp : EmptyFilters k
  rseq : NoRseqData k
  noNotify : NoRseqNotify k
  noPendingExecs : k.pendingExecs.isEmpty = true
  noExecPhase : NoExecPhase k
  noStarting : NoStarting k
  waits : GateWaits k
  pid1Settled : Pid1TaskSettled k
  sockets : OnlyVsockSockets k
  noKvm : VM.NoKvm k
  bssValid : ParentBssValid k

/-- A reflexive, transitive transition relation preserving `PrefixData` and preserving PID 1's BSS
bytes at every address satisfying `P`. When `P` holds everywhere (`∀ a, P a`), the transition is
also a `BssStep`. -/
structure AvoidRel (P : Nat → Prop) (k u : KernelData) : Prop where
  prefixData : PrefixData k → PrefixData u
  bytes : PrefixData k → ∀ a, Pid1BssAddress a → P a → gateByteData u a = gateByteData k a
  bssAll : (∀ a, P a) → PrefixData k → BssStep k u

namespace AvoidRel

theorem refl (P : Nat → Prop) (k : KernelData) : AvoidRel P k k :=
  ⟨id, fun _ _ _ _ => rfl, fun _ _ => .refl k⟩

theorem trans {P : Nat → Prop} {a b c : KernelData}
    (ab : AvoidRel P a b) (bc : AvoidRel P b c) : AvoidRel P a c :=
  ⟨fun pk => bc.prefixData (ab.prefixData pk),
   fun pk addr range pa => (bc.bytes (ab.prefixData pk) addr range pa).trans (ab.bytes pk addr range pa),
   fun hall pk => (ab.bssAll hall pk).trans (bc.bssAll hall (ab.prefixData pk))⟩

theorem mono {P Q : Nat → Prop} {k u : KernelData} (sub : ∀ a, Q a → P a)
    (h : AvoidRel P k u) : AvoidRel Q k u :=
  ⟨h.prefixData, fun pk a range qa => h.bytes pk a range (sub a qa),
   fun hall pk => h.bssAll (fun a => sub a (hall a)) pk⟩

/-- `AvoidRel P` preserves `SlotSaved` whenever every byte of `f` lies in BSS and satisfies `P`. -/
theorem slotSaved {P : Nat → Prop} {s u : KernelState} {f : CallFrame}
    (rel : AvoidRel P s.external u.external) (pk : PrefixData s.external)
    (old : SlotSaved s f) (lo : 0x408000 ≤ f.slot.toNat) (hi : f.slot.toNat + 8 ≤ 0x554728)
    (covered : ∀ j < 8, P (f.slot.toNat + j)) : SlotSaved u f := by
  intro j hj
  have addrEq : (f.slot + BitVec.ofNat 64 j).toNat = f.slot.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have range : Pid1BssAddress (f.slot + BitVec.ofNat 64 j).toNat := by unfold Pid1BssAddress; omega
  have pa : P (f.slot + BitVec.ofNat 64 j).toNat := addrEq ▸ covered j hj
  exact (rel.bytes pk _ range pa).trans (old j hj)

/-- A `BssStep` preserves `gateByteData` at every `Pid1BssAddress` given `PrefixData k`. -/
theorem gateByteData_of_bss {k u : KernelData} (pk : PrefixData k) (step : BssStep k u)
    {a : Nat} (range : Pid1BssAddress a) : gateByteData u a = gateByteData k a := by
  have frame := step pk.peerPages.2
  obtain ⟨sp0, pm0, pb0, hsp0, hmap0, hback0, hkind0, hwr0, _, _⟩ := pk.bssValid.bssMapping a range
  obtain ⟨homit, hlow⟩ := pk.peerPages.1 sp0 a pm0 pb0 hsp0 hmap0 hkind0 hwr0 hback0
  have hnotFile : pb0 ∉ k.fileSystem.pages :=
    pk.peerPages.2.apart a pb0 ⟨sp0, pm0, hsp0, hmap0, hback0, hkind0, hwr0⟩
  have prot : ProtectedPage k pb0 := ⟨homit, hlow, hnotFile, a, pm0, range, by simp [hsp0, hmap0], hback0⟩
  have huser : AddressSpace.isUserAddress a = true :=
    decide_eq_true (show a < 2^47 - 4096 by unfold Pid1BssAddress at range; omega)
  unfold gateByteData
  cases ht : k.task? pid1 with
  | none =>
    have htu : u.task? pid1 = none := by
      have eq := frame.pid1Space
      rw [ht, Option.map_none] at eq
      cases hu : u.task? pid1 with
      | none => rfl
      | some _ => rw [hu] at eq; cases eq
    simp [htu]
  | some t =>
    have tsp : t.space = ⟨0⟩ := pk.bssValid.pid1Space t ht
    have htu : ∃ tu, u.task? pid1 = some tu ∧ tu.space = ⟨0⟩ := by
      have eq := frame.pid1Space
      rw [ht, Option.map_some, tsp] at eq
      cases hu : u.task? pid1 with
      | none => rw [hu] at eq; cases eq
      | some tu =>
        rw [hu, Option.map_some] at eq
        exact ⟨tu, rfl, Option.some.inj eq⟩
    obtain ⟨tu, htu, tusp⟩ := htu
    have hmapu : (u.space? ⟨0⟩).bind (·.mappingAt? a) = some pm0 := by
      rw [frame.bssMap a range, hsp0, Option.bind_some, hmap0]
    cases hspu : u.space? ⟨0⟩ with
    | none => rw [hspu] at hmapu; cases hmapu
    | some parentu =>
      rw [hspu, Option.bind_some] at hmapu
      simp only [bind, Option.bind, htu, tsp, tusp, hsp0, hspu, huser, ite_true]
      by_cases ok : pm0.permissions.allows .read = true
      · simp only [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
          hmap0, hmapu, hback0, Option.map_some, ok, ite_true]
        exact congrArg some (frame.pages pb0 prot (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide)))
      · simp [AddressSpace.readByte?, AddressSpace.resolve, bind, Option.bind,
          hmap0, hmapu, hback0, Option.map_some, ok]

/-- Universal constructor from a `BssStep` (works for every predicate `P`). -/
theorem of_bss {P : Nat → Prop} {k u : KernelData}
    (bss : PrefixData k → BssStep k u)
    (actions : PrefixData k → Files.defaultActions u)
    (sec : PrefixData k → EmptyFilters u)
    (rseq : PrefixData k → NoRseqData u)
    (notify : PrefixData k → NoRseqNotify u)
    (execs : PrefixData k → u.pendingExecs.isEmpty = true)
    (noExec : PrefixData k → NoExecPhase u)
    (noStart : PrefixData k → NoStarting u)
    (waits : PrefixData k → GateWaits u)
    (settled : PrefixData k → Pid1TaskSettled u)
    (socks : PrefixData k → OnlyVsockSockets u)
    (kvm : PrefixData k → VM.NoKvm u)
    (valid : PrefixData k → ParentBssValid u) : AvoidRel P k u :=
  ⟨fun pk => ⟨⟨(bss pk pk.peerPages.2).peerOmitKept pk.peerPages.1, (bss pk pk.peerPages.2).allocKept⟩,
    actions pk, sec pk, rseq pk,
    notify pk, execs pk, noExec pk, noStart pk, waits pk, settled pk, socks pk, kvm pk, valid pk⟩,
   fun pk _ range _ => gateByteData_of_bss pk (bss pk) range,
   fun _ pk => bss pk⟩

private theorem noKvm_of_tables {k u : KernelData} (h : VM.NoKvm k)
    (hof : u.openFiles = k.openFiles) (hkvm : u.drivers.kvm = k.drivers.kvm) : VM.NoKvm u :=
  ⟨fun id f hf => h.files id f (by simpa only [hof] using hf), by rw [hkvm]; exact h.vms⟩

/-- Change outside all tables observed by `PrefixData`. -/
theorem of_same {P : Nat → Prop} {k u : KernelData}
    (spaces : u.spaces = k.spaces := by rfl)
    (backing : u.backing = k.backing := by rfl)
    (files : u.fileSystem = k.fileSystem := by rfl)
    (tasks : u.tasks = k.tasks := by rfl)
    (processes : u.processes = k.processes := by rfl)
    (execs : u.pendingExecs = k.pendingExecs := by rfl)
    (sockets : u.sockets = k.sockets := by rfl)
    (openFiles : u.openFiles = k.openFiles := by rfl)
    (kvm : u.drivers.kvm = k.drivers.kvm := by rfl) : AvoidRel P k u :=
  of_bss (fun _ => BssStep.of_tables spaces backing files
      (fun _ t h => ⟨t, by simpa only [KernelData.task?, tasks] using h, rfl⟩)
      (by simp only [KernelData.task?, tasks]))
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, processes] using h))
    (fun pk tid t h => pk.seccomp tid t (by simpa only [KernelData.task?, tasks] using h))
    (fun pk tid t h => pk.rseq tid t (by simpa only [KernelData.task?, tasks] using h))
    (fun pk tid t h => pk.noNotify tid t (by simpa only [KernelData.task?, tasks] using h))
    (fun pk => execs ▸ pk.noPendingExecs)
    (fun pk tid t h => pk.noExecPhase tid t (by simpa only [KernelData.task?, tasks] using h))
    (fun pk tid t c a h => pk.noStarting tid t c a (by simpa only [KernelData.task?, tasks] using h))
    (fun pk tid t e w h => pk.waits tid t e w (by simpa only [KernelData.task?, tasks] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, tasks] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, sockets] using h))
    (fun pk => noKvm_of_tables pk.noKvm openFiles kvm)
    (fun pk => pk.bssValid.of_sameSpace0 (by simp only [KernelData.space?, spaces])
      (fun t ht => pk.bssValid.pid1Space t (by simpa only [KernelData.task?, tasks] using ht))
      (by rw [backing]; exact Nat.le_refl _))

theorem current (P : Nat → Prop) (k : KernelData) (c : Option Tid) :
    AvoidRel P k {k with current := c} := of_same

theorem modifyProcess (P : Nat → Prop) (k : KernelData) (pid : ProcessId) (f : Process → Process)
    (actions : ∀ p, (f p).signalActions = p.signalActions) :
    AvoidRel P k (k.modifyProcess pid f) :=
  of_bss (fun _ => BssStep.modifyProcess k pid f)
    (fun pk id p got sig => by
      simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
        Std.TreeMap.getElem?_modify] at got
      split at got
      · obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp got
        simpa only [Process.action, actions old] using pk.defaultActions pid old was sig
      · exact pk.defaultActions id p got sig)
    (fun pk => pk.seccomp) (fun pk => pk.rseq) (fun pk => pk.noNotify)
    (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase) (fun pk => pk.noStarting)
    (fun pk => pk.waits) (fun pk => pk.pid1Settled) (fun pk => pk.sockets)
    (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _))

theorem modifyTask (P : Nat → Prop) (k : KernelData) (tid : Tid) (f : Task → Task)
    (space : ∀ t, (f t).space = t.space)
    (sec : ∀ t, t.seccompFilters = [] → (f t).seccompFilters = [])
    (rseq : ∀ t, t.rseq = none → (f t).rseq = none)
    (notify : ∀ t, t.rseq = none → t.rseqNotify = false → (f t).rseqNotify = false)
    (noExec : ∀ t, t.phase ≠ .exec → (f t).phase ≠ .exec)
    (noStart : ∀ t c a, (∀ c' a', t.phase ≠ .starting c' a') → (f t).phase ≠ .starting c a)
    (waits : ∀ t e w, (∀ e' w', t.phase = .blocked e' w' → GateWait w') →
      (f t).phase = .blocked e w → GateWait w)
    (settled : tid = pid1 → ∀ t, Pid1Settled t → Pid1Settled (f t)) :
    AvoidRel P k (k.modifyTask tid f) :=
  of_bss (fun _ => BssStep.modifyTask k tid f space)
    (fun pk => pk.defaultActions)
    (fun pk i t got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact sec o (pk.seccomp _ o was)
      · exact pk.seccomp i t got)
    (fun pk i t got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact rseq o (pk.rseq _ o was)
      · exact pk.rseq i t got)
    (fun pk i t got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact notify o (pk.rseq _ o was) (pk.noNotify _ o was)
      · exact pk.noNotify i t got)
    (fun pk => pk.noPendingExecs)
    (fun pk i t got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact noExec o (pk.noExecPhase _ o was)
      · exact pk.noExecPhase i t got)
    (fun pk i t c a got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact noStart o c a (fun c' a' => pk.noStarting _ o c' a' was)
      · exact pk.noStarting i t c a got)
    (fun pk i t e w got => by
      rw [task?_modifyTask] at got
      split at got
      · obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact waits o e w (fun e' w' => pk.waits _ o e' w' was)
      · exact pk.waits i t e w got)
    (fun pk t got => by
      rw [task?_modifyTask] at got
      split at got
      · rename_i eq
        obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact settled eq o (pk.pid1Settled o (eq ▸ was))
      · exact pk.pid1Settled t got)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 rfl (fun t got => by
      rw [task?_modifyTask] at got
      split at got
      · rename_i eq
        obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
        exact (space o).trans (pk.bssValid.pid1Space o (eq ▸ was))
      · exact pk.bssValid.pid1Space t got) (Nat.le_refl _))

theorem setTask (P : Nat → Prop) (k : KernelData) (tid : Tid) (new : Task) {old : Task}
    (found : k.task? tid = some old)
    (space : new.space = old.space)
    (sec : old.seccompFilters = [] → new.seccompFilters = [])
    (rseq : old.rseq = none → new.rseq = none)
    (notify : old.rseq = none → old.rseqNotify = false → new.rseqNotify = false)
    (noExec : old.phase ≠ .exec → new.phase ≠ .exec)
    (noStart : ∀ c a, (∀ c' a', old.phase ≠ .starting c' a') → new.phase ≠ .starting c a)
    (waits : ∀ e w, (∀ e' w', old.phase = .blocked e' w' → GateWait w') →
      new.phase = .blocked e w → GateWait w)
    (settled : tid = pid1 → Pid1Settled old → Pid1Settled new) :
    AvoidRel P k (k.setTask tid new) :=
  of_bss (fun _ => BssStep.setTask k tid new found space.symm)
    (fun pk => pk.defaultActions)
    (fun pk i t got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact sec (pk.seccomp tid old found)
      · exact pk.seccomp i t got)
    (fun pk i t got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact rseq (pk.rseq tid old found)
      · exact pk.rseq i t got)
    (fun pk i t got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact notify (pk.rseq tid old found) (pk.noNotify tid old found)
      · exact pk.noNotify i t got)
    (fun pk => pk.noPendingExecs)
    (fun pk i t got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact noExec (pk.noExecPhase tid old found)
      · exact pk.noExecPhase i t got)
    (fun pk i t c a got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact noStart c a (fun c' a' => pk.noStarting tid old c' a' found)
      · exact pk.noStarting i t c a got)
    (fun pk i t e w got => by
      rw [task?_setTask] at got
      split at got
      · cases got; exact waits e w (fun e' w' => pk.waits tid old e' w' found)
      · exact pk.waits i t e w got)
    (fun pk t got => by
      rw [task?_setTask] at got
      split at got
      · rename_i eq; cases got; exact settled eq (pk.pid1Settled old (eq ▸ found))
      · exact pk.pid1Settled t got)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 rfl (fun t got => by
      rw [task?_setTask] at got
      split at got
      · rename_i eq; cases got; exact space.trans (pk.bssValid.pid1Space old (eq ▸ found))
      · exact pk.bssValid.pid1Space t got) (Nat.le_refl _))

theorem copyToUser_peer {P : Nat → Prop} {k u : KernelData} {tid : Tid} {addr : Nat}
    {bytes : List UInt8} (cur : k.current = some tid) (other : tid ≠ pid1)
    (written : k.copyToUser addr bytes = some u) : AvoidRel P k u := by
  have hmeta : u.tasks = k.tasks ∧ u.processes = k.processes ∧ u.fileSystem = k.fileSystem ∧
      u.openFiles = k.openFiles ∧ u.sockets = k.sockets ∧ u.drivers.kvm = k.drivers.kvm ∧
      u.pendingExecs = k.pendingExecs := by
    unfold KernelData.copyToUser at written
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
    obtain ⟨task, _, _, _, _, _, rfl⟩ := written
    have go (n page : Nat) (s : KernelData) :
        (KernelData.copyFilePages.go task.space s page n).tasks = s.tasks ∧
        (KernelData.copyFilePages.go task.space s page n).processes = s.processes ∧
        (KernelData.copyFilePages.go task.space s page n).fileSystem = s.fileSystem ∧
        (KernelData.copyFilePages.go task.space s page n).openFiles = s.openFiles ∧
        (KernelData.copyFilePages.go task.space s page n).sockets = s.sockets ∧
        (KernelData.copyFilePages.go task.space s page n).drivers.kvm = s.drivers.kvm ∧
        (KernelData.copyFilePages.go task.space s page n).pendingExecs = s.pendingExecs := by
      induction n generalizing s page with
      | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | succ n ih =>
        simp only [KernelData.copyFilePages.go]
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        split <;> try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases got : s.copyFilePage task.space page with
        | none => exact ih _ _
        | some ch =>
          have hch : ch.tasks = s.tasks ∧ ch.processes = s.processes ∧ ch.fileSystem = s.fileSystem ∧
              ch.openFiles = s.openFiles ∧ ch.sockets = s.sockets ∧ ch.drivers.kvm = s.drivers.kvm ∧
              ch.pendingExecs = s.pendingExecs := by
            unfold KernelData.copyFilePage at got
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
            obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := got
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have r := ih (page + 1) ch
          exact ⟨r.1.trans hch.1, r.2.1.trans hch.2.1, r.2.2.1.trans hch.2.2.1,
            r.2.2.2.1.trans hch.2.2.2.1, r.2.2.2.2.1.trans hch.2.2.2.2.1,
            r.2.2.2.2.2.1.trans hch.2.2.2.2.2.1, r.2.2.2.2.2.2.trans hch.2.2.2.2.2.2⟩
    unfold KernelData.copyFilePages
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact go _ _ k
  have hvalid : PrefixData k → ParentBssValid u := by
    intro pk
    unfold KernelData.copyToUser at written
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
    obtain ⟨task, _, _, _, b', hw, rfl⟩ := written
    have vMid := pk.bssValid.copyFilePages task.space addr bytes.length
    exact vMid.of_sameSpace0 rfl vMid.pid1Space (Nat.le_of_eq (LinuxUserProofs.VM.writeBytes_nextPage hw).symm)
  exact of_bss (fun _ => BssStep.copyToUser_peer cur other written)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk => hmeta.2.2.2.2.2.2 ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.2.1] using h))
    (fun pk => noKvm_of_tables pk.noKvm hmeta.2.2.2.1 hmeta.2.2.2.2.2.1)
    hvalid

/-- PID 1's own `copyToUser` satisfies `AvoidRel P` whenever `[addr, addr + bytes.length)` is
disjoint from `P`. -/
theorem copyToUser_parent {P : Nat → Prop} {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (cur : k.current = some pid1) (written : k.copyToUser addr bytes = some u)
    (disj : ∀ i < bytes.length, ¬ P (addr + i)) : AvoidRel P k u := by
  refine ⟨fun pk => ?_, fun pk a range pa => ?_, fun hall _ => ?_⟩
  · obtain ⟨vOut, hpage, _, htk, hpr, _, _, hof, hsk, hkvm, hex, _⟩ :=
      pk.bssValid.copyToUser_parent cur written
    exact ⟨peerPages_step pk.peerPages hpage,
      fun pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hpr] using h),
      fun i t h => pk.seccomp i t (by simpa only [KernelData.task?, htk] using h),
      fun i t h => pk.rseq i t (by simpa only [KernelData.task?, htk] using h),
      fun i t h => pk.noNotify i t (by simpa only [KernelData.task?, htk] using h),
      hex ▸ pk.noPendingExecs,
      fun i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, htk] using h),
      fun i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, htk] using h),
      fun i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, htk] using h),
      fun t h => pk.pid1Settled t (by simpa only [KernelData.task?, htk] using h),
      fun id s h => pk.sockets id s (by simpa only [KernelData.socket?, hsk] using h),
      noKvm_of_tables pk.noKvm hof hkvm,
      vOut⟩
  · obtain ⟨_, _, hbytes, _⟩ := pk.bssValid.copyToUser_parent cur written
    exact hbytes a range (fun i hi eq => disj i hi (eq ▸ pa))
  · cases bytes with
    | nil =>
      have eq : u = k := by
        unfold KernelData.copyToUser KernelData.copyFilePages at written
        simp only [List.length_nil, beq_self_eq_true, ite_true, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
        obtain ⟨_, _, sp, _, b', hw, rfl⟩ := written
        unfold AddressSpace.writeBytes at hw
        simp only [Option.bind_eq_bind, guard, List.zipIdx_nil, List.foldl_nil] at hw
        split at hw
        · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hw
          cases hw; rfl
        · simp [failure] at hw
      rw [eq]; exact .refl k
    | cons _ _ => exact absurd (hall addr) (disj 0 (Nat.zero_lt_succ _))

theorem failedStore (P : Nat → Prop) (k : KernelData) (addr n : Nat) :
    AvoidRel P k (k.failedStore addr n) := by
  have hmeta : (k.failedStore addr n).tasks = k.tasks ∧
      (k.failedStore addr n).processes = k.processes ∧
      (k.failedStore addr n).openFiles = k.openFiles ∧
      (k.failedStore addr n).sockets = k.sockets ∧
      (k.failedStore addr n).drivers.kvm = k.drivers.kvm ∧
      (k.failedStore addr n).pendingExecs = k.pendingExecs := by
    unfold KernelData.failedStore
    cases k.currentTask? with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some task =>
      dsimp only
      split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · suffices h : ∀ (l : List Nat) (s : KernelData),
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).tasks = s.tasks ∧
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).processes = s.processes ∧
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).openFiles = s.openFiles ∧
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).sockets = s.sockets ∧
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).drivers.kvm = s.drivers.kvm ∧
              (l.foldl (fun state page => (state.copyFilePage task.space page).getD state) s).pendingExecs = s.pendingExecs from h _ k
          intro l
          induction l with
          | nil => intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          | cons pg rest ih =>
            intro s
            rw [List.foldl_cons]
            cases hcf : s.copyFilePage task.space pg with
            | none => exact ih s
            | some ch =>
              have hch : ch.tasks = s.tasks ∧ ch.processes = s.processes ∧ ch.openFiles = s.openFiles ∧
                  ch.sockets = s.sockets ∧ ch.drivers.kvm = s.drivers.kvm ∧ ch.pendingExecs = s.pendingExecs := by
                unfold KernelData.copyFilePage at hcf
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hcf
                obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := hcf
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              have r := ih ch
              exact ⟨r.1.trans hch.1, r.2.1.trans hch.2.1, r.2.2.1.trans hch.2.2.1,
                r.2.2.2.1.trans hch.2.2.2.1, r.2.2.2.2.1.trans hch.2.2.2.2.1,
                r.2.2.2.2.2.trans hch.2.2.2.2.2⟩
  have hvalid : PrefixData k → ParentBssValid (k.failedStore addr n) := by
    intro pk
    unfold KernelData.failedStore
    cases k.currentTask? with
    | none => exact pk.bssValid
    | some task =>
      dsimp only
      split
      · exact pk.bssValid
      · split
        · exact pk.bssValid
        · apply List.foldlRecOn (motive := ParentBssValid) _ _ pk.bssValid
          intro u vu pg _
          cases hcf : u.copyFilePage task.space pg with
          | none => exact vu
          | some ch => exact vu.copyFilePage hcf
  exact of_bss (fun pk => BssStep.failedStore_any k addr n pk.bssValid.bssAnon)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
    (fun pk => noKvm_of_tables pk.noKvm hmeta.2.2.1 hmeta.2.2.2.2.1)
    hvalid

theorem unmapPages_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) : AvoidRel P k (k.unmapPages id start count) :=
  of_bss (fun _ => BssStep.unmapPages_peer k peer start count)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k peer _)
      pk.bssValid.pid1Space (Nat.le_refl _))

theorem splitRange_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) : AvoidRel P k (k.modifySpace id (·.splitRange start count)) :=
  of_bss (fun _ => BssStep.splitRange_peer k peer start count)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k peer _)
      pk.bssValid.pid1Space (Nat.le_refl _))

theorem protectPages_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions) :
    AvoidRel P k (k.modifySpace id (·.protectPages start count perm)) :=
  of_bss (fun _ => BssStep.protectPages_peer k peer start count perm)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k peer _)
      pk.bssValid.pid1Space (Nat.le_refl _))

theorem programBreak_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (brk : AddressSpace.ProgramBreak) :
    AvoidRel P k (k.modifySpace id fun sp => {sp with programBreak := brk}) :=
  of_bss (fun _ => BssStep.programBreak_peer k peer brk)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0 (TwoProcessFrame.modifySpace_peer k peer _)
      pk.bssValid.pid1Space (Nat.le_refl _))

theorem mapFreshPages_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions)
    (kind : AddressSpace.BackingKind := .privateAnonymous) (down : Bool := false) :
    AvoidRel P k (k.mapFreshPages id start count perm kind down) :=
  of_bss (fun _ => BssStep.mapFreshPages_peer k peer start count perm kind down)
    (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
    (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
    (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
    (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
    (fun pk => pk.bssValid.of_sameSpace0
      (by unfold KernelData.mapFreshPages; exact TwoProcessFrame.modifySpace_peer _ peer _)
      pk.bssValid.pid1Space (Nat.le_add_right _ _))

theorem grow_peer (P : Nat → Prop) (k : KernelData) {id : AddressSpaceId} (peer : id ≠ ⟨0⟩)
    (start count : Nat) (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    AvoidRel P k (StackGrowth.grow k id start count perm kind) := by
  have hmeta : (StackGrowth.grow k id start count perm kind).tasks = k.tasks ∧
      (StackGrowth.grow k id start count perm kind).processes = k.processes ∧
      (StackGrowth.grow k id start count perm kind).openFiles = k.openFiles ∧
      (StackGrowth.grow k id start count perm kind).sockets = k.sockets ∧
      (StackGrowth.grow k id start count perm kind).drivers.kvm = k.drivers.kvm ∧
      (StackGrowth.grow k id start count perm kind).pendingExecs = k.pendingExecs := by
    unfold StackGrowth.grow; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact of_bss (fun _ => BssStep.grow_peer k peer start count perm kind)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
    (fun pk => noKvm_of_tables pk.noKvm hmeta.2.2.1 hmeta.2.2.2.2.1)
    (fun pk => by
      have hsp : (StackGrowth.grow k id start count perm kind).space? ⟨0⟩ = k.space? ⟨0⟩ := by
        unfold StackGrowth.grow
        split
        · rfl
        · rw [TwoProcessFrame.modifySpace_peer _ peer _]
          unfold KernelData.mapFreshPages
          exact TwoProcessFrame.modifySpace_peer _ peer _
      exact pk.bssValid.of_sameSpace0 hsp
        (fun t ht => pk.bssValid.pid1Space t (by simpa only [KernelData.task?, hmeta.1] using ht))
        (by rw [VM.stackGrowth_nextPage]; exact Nat.le_add_right _ _))

theorem writeFile (P : Nat → Prop) (k : KernelData) (file : FileId) (pos : Nat)
    (bytes : List UInt8) : AvoidRel P k (k.writeFile file pos bytes) := by
  have hmeta : (k.writeFile file pos bytes).tasks = k.tasks ∧
      (k.writeFile file pos bytes).processes = k.processes ∧
      (k.writeFile file pos bytes).openFiles = k.openFiles ∧
      (k.writeFile file pos bytes).sockets = k.sockets ∧
      (k.writeFile file pos bytes).drivers.kvm = k.drivers.kvm ∧
      (k.writeFile file pos bytes).pendingExecs = k.pendingExecs := by
    unfold KernelData.writeFile
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases k.fileSystem.contents.get? file with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some c => cases c with
        | unknown _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | known _ _ => exact BssStep.syncFile_meta _ file
  exact of_bss (fun pk => (BssStep.writeFile_step k file pos bytes pk.bssValid).1)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
    (fun pk => noKvm_of_tables pk.noKvm hmeta.2.2.1 hmeta.2.2.2.2.1)
    (fun pk => (BssStep.writeFile_step k file pos bytes pk.bssValid).2 pk.peerPages.2)

theorem truncateFileContents (P : Nat → Prop) (k : KernelData) (file : FileId) (size : Nat) :
    AvoidRel P k (k.truncateFileContents file size) := by
  have hmeta : (k.truncateFileContents file size).tasks = k.tasks ∧
      (k.truncateFileContents file size).processes = k.processes ∧
      (k.truncateFileContents file size).openFiles = k.openFiles ∧
      (k.truncateFileContents file size).sockets = k.sockets ∧
      (k.truncateFileContents file size).drivers.kvm = k.drivers.kvm ∧
      (k.truncateFileContents file size).pendingExecs = k.pendingExecs := by
    unfold KernelData.truncateFileContents
    cases k.fileSystem.contents.get? file with
    | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some _ => exact BssStep.syncFile_meta _ file
  exact of_bss (fun pk => (BssStep.truncateFileContents_step k file size pk.bssValid).1)
    (fun pk pid p h => pk.defaultActions pid p (by simpa only [KernelData.process?, hmeta.2.1] using h))
    (fun pk i t h => pk.seccomp i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.rseq i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t h => pk.noNotify i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk => hmeta.2.2.2.2.2 ▸ pk.noPendingExecs)
    (fun pk i t h => pk.noExecPhase i t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t c a h => pk.noStarting i t c a (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk i t e w h => pk.waits i t e w (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk t h => pk.pid1Settled t (by simpa only [KernelData.task?, hmeta.1] using h))
    (fun pk id s h => pk.sockets id s (by simpa only [KernelData.socket?, hmeta.2.2.2.1] using h))
    (fun pk => noKvm_of_tables pk.noKvm hmeta.2.2.1 hmeta.2.2.2.2.1)
    (fun pk => (BssStep.truncateFileContents_step k file size pk.bssValid).2 pk.peerPages.2)

theorem truncateFile (P : Nat → Prop) (k : KernelData) (file : FileId) (size : Nat)
    (cred : Credentials) : AvoidRel P k (k.truncateFile file size cred) := by
  unfold KernelData.truncateFile
  cases k.fileSystem.contents.get? file with
  | none => exact .refl P k
  | some _ =>
    dsimp only
    exact (truncateFileContents P k file size).trans
      (of_bss (fun _ => fun alloc => BssFrame.of_pageFrame alloc (fun _ _ => rfl) rfl (fun _ _ _ _ => rfl)
        ⟨Nat.le_refl _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem,
          fun _ sp found q _ hit => .inl ⟨sp, q, found, hit⟩,
          fun addr _ page => .inl ⟨addr, page⟩⟩)
        (fun pk => pk.defaultActions) (fun pk => pk.seccomp) (fun pk => pk.rseq)
        (fun pk => pk.noNotify) (fun pk => pk.noPendingExecs) (fun pk => pk.noExecPhase)
        (fun pk => pk.noStarting) (fun pk => pk.waits) (fun pk => pk.pid1Settled)
        (fun pk => pk.sockets) (fun pk => noKvm_of_tables pk.noKvm rfl rfl)
        (fun pk => pk.bssValid.of_sameSpace0 rfl pk.bssValid.pid1Space (Nat.le_refl _)))

end AvoidRel

end ProvableZdr.Gate.Proof
