import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Contracts.Wire.ReadResumeStep
import ProvableZdr.Gate.Contracts.Sink.Read

/-! # BSS frame of PID 1's `SYS_read` at `readFrame` (reply and resume)

Copy of the second part of a longer `Contracts/Receive/ReadFrameSyscall.lean`, the part not
copied into the main proof's `Contracts/Receive/ReadFrameSyscall.lean`. The private helpers it uses from
the first part (`bss_accessiblePrefix`, `queueCopied_bssRel`, `queueFault_bssRel`,
`vsock_receive_bssRel`) are re-copied here privately.
Two private lemmas needed small fixes for this proof (`vsock_receive_bss_no_grewStack`,
`resumeStep_bss_no_grewStack`). The two exported theorems take the source `ProcessDomain` for any
child (the original fixed `none`) and return it for the same child. Declarations live in
`ProvableZdr.Gate.Proof.ReadParts` so they never clash with a later full copy in `Receive`.

Exports:
* `read_reply_bss_rel`: a PID-1 `SYS_read` `.reply` at `readFrame` into a BSS buffer preserves
  `ReadBssRel` and `ModelFileReady`, and returns or blocks.
* `read_resume_bss_rel`: the same for the `.resume` of a blocked PID-1 read. -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open LinuxUserProofs.EngineProjection LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open LinuxUser.Syscalls.Socket.Message LinuxUser.Syscalls.Files
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge
open Contracts.Wire Receive

/-! ## `KRel`: `ReadBssRel` plus the frame facts it omits

`ReadKernelFrame` and the blocked-session fact also need the ttys, the task keys, the backing
pages that back no BSS byte, and the connected vsock peers. `KRel` carries them next to
`ReadBssRel`. -/

/-- The parts of a PID-1 BSS read's kernel frame that `ReadBssRel` omits. -/
structure ReadExtra (k u : KernelData) : Prop where
  ttys : u.ttys = k.ttys
  taskKeys : ∀ t, t ∈ u.tasks → t ∈ k.tasks
  bssPages : ∀ p, (∀ sp, k.space? ⟨0⟩ = some sp → ∀ a, Pid1BssAddress a → VM.backingPage sp a ≠ some p) →
    ∀ off < BackingStore.pageSize, u.backing.read p off = k.backing.read p off
  peers : ∀ id (sock : LinuxUser.Socket) remote q, k.socket? id = some sock →
    sock.protocolState = .vsock (.connected remote q) →
    ∃ sock' q', u.socket? id = some sock' ∧
      sock'.protocolState = .vsock (.connected remote q')

/-- `ReadBssRel` together with `ReadExtra`. -/
structure KRel (buf count : Nat) (k u : KernelData) : Prop where
  bss : ReadBssRel buf count k u
  extra : ReadExtra k u

/-- Socket `id` is a vsock connected to `peer`. -/
def PeerAt (k : KernelData) (id : SocketId) (peer : LinuxUser.Socket.VsockAddress) : Prop :=
  ∃ sock q, k.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q)

private theorem socket?_modifySocket (k : KernelData) (id other : SocketId)
    (f : LinuxUser.Socket → LinuxUser.Socket) :
    (k.modifySocket id f).socket? other = if id = other then (k.socket? other).map f else k.socket? other := by
  by_cases same : id = other
  · subst other
    simp [KernelData.modifySocket, KernelData.socket?, SocketTable.modify, SocketTable.socket?]
  · have diff : compare id other ≠ .eq := by simpa using same
    simp [KernelData.modifySocket, KernelData.socket?, SocketTable.modify, SocketTable.socket?,
      Std.TreeMap.getElem?_modify, same, diff]

namespace KRel

theorem refl (buf count : Nat) (k : KernelData) : KRel buf count k k :=
  ⟨.refl _ _ _, rfl, fun _ h => h, fun _ _ _ _ => rfl, fun _ sock _ q h1 h2 => ⟨sock, q, h1, h2⟩⟩

theorem trans {buf count : Nat} {k v u : KernelData} (a : KRel buf count k v) (b : KRel buf count v u) :
    KRel buf count k u :=
  ⟨a.bss.trans b.bss, b.extra.ttys.trans a.extra.ttys,
   fun t h => a.extra.taskKeys t (b.extra.taskKeys t h),
   fun p hp off ho => (b.extra.bssPages p
     (fun sp hsp => hp sp (by simpa only [KernelData.space?, a.bss.spaces] using hsp)) off ho).trans
     (a.extra.bssPages p hp off ho),
   fun id sock remote q h1 h2 => by
     obtain ⟨s1, q1, h3, h4⟩ := a.extra.peers id sock remote q h1 h2
     exact b.extra.peers id s1 remote q1 h3 h4⟩

theorem peerAt {buf count : Nat} {k u : KernelData} (r : KRel buf count k u) {id peer}
    (h : PeerAt k id peer) : PeerAt u id peer := by
  obtain ⟨sock, q, h1, h2⟩ := h
  exact r.extra.peers id sock peer q h1 h2

theorem of_queuedState {buf count : Nat} {k : KernelData} {id peer q rest} (h : PeerAt k id peer) :
    KRel buf count k (queuedState k id peer q rest) := by
  obtain ⟨s0, q0, hs, hc⟩ := h
  refine ⟨.of_queuedState .., rfl, fun _ h => h, fun _ _ _ _ => rfl, fun id' sock remote q' h1 h2 => ?_⟩
  rw [queuedState, socket?_modifySocket]
  by_cases same : id = id'
  · subst same
    have e0 : s0 = sock := Option.some.inj (hs.symm.trans h1)
    rw [← e0] at h2
    have e := hc.symm.trans h2
    injection e with e
    injection e with e1 _
    subst e1
    exact ⟨{s0 with protocolState := .vsock (.connected peer {q with received := rest})},
      {q with received := rest}, by simp [hs], rfl⟩
  · simp only [same, ↓reduceIte]
    exact ⟨sock, q', h1, h2⟩

theorem of_setTask_pid1 (buf count : Nat) (k : KernelData) (t t' : Task)
    (hFind : k.task? pid1 = some t) (hSp : t'.space = t.space) (hFt : t'.fileTable = t.fileTable) :
    KRel buf count k (k.setTask pid1 t') := by
  refine ⟨.of_setTask_pid1 _ _ _ t t' hFind hSp hFt, rfl, fun tid member => ?_, fun _ _ _ _ => rfl,
    fun _ sock _ q h1 h2 => ⟨sock, q, h1, h2⟩⟩
  change tid ∈ k.tasks.insert pid1 _ at member
  rcases Std.TreeMap.mem_insert.mp member with same | other
  · obtain rfl : pid1 = tid := Std.LawfulEqCmp.eq_of_compare same
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hFind)
  · exact other

theorem of_current (buf count : Nat) (k : KernelData) (cur : Option Tid) :
    KRel buf count k {k with current := cur} :=
  ⟨⟨fun t h => ⟨t, h, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
   rfl, fun _ h => h, fun _ _ _ _ => rfl, fun _ sock _ q h1 h2 => ⟨sock, q, h1, h2⟩⟩

theorem modelFileReady {s u : KernelState} {buf count off : Nat}
    (rel : KRel buf count s.external u.external)
    (disj : ∀ i < count, ∀ j < 4, buf + i ≠ 0x5510dc + j)
    (hr : ModelFileReady s off) : ModelFileReady u off :=
  rel.bss.modelFileReady disj hr

end KRel

private theorem bss_copyFilePages_id {k : KernelData} {addr len : Nat} (ready : BssSpaceReady k)
    (hSub : ∀ i < len, Pid1BssAddress (addr + i)) : k.copyFilePages ⟨0⟩ addr len = k := by
  obtain ⟨sp, hsp, hbss, _⟩ := ready.space
  have hCopyNone : ∀ page, addr / BackingStore.pageSize ≤ page →
      page ≤ (addr + len - 1) / BackingStore.pageSize → len ≠ 0 →
      k.copyFilePage ⟨0⟩ page = none := by
    intro page hlo hhi hne0
    let x := max addr (page * BackingStore.pageSize)
    have hxGe : addr ≤ x := Nat.le_max_left _ _
    have hxLt : x < addr + len := by
      unfold x
      apply Nat.max_lt.mpr
      refine ⟨by omega, ?_⟩
      have hdiv : page * BackingStore.pageSize ≤ ((addr + len - 1) / BackingStore.pageSize) * BackingStore.pageSize :=
        Nat.mul_le_mul_right _ hhi
      have hle : ((addr + len - 1) / BackingStore.pageSize) * BackingStore.pageSize ≤ addr + len - 1 :=
        Nat.div_mul_le_self _ _
      omega
    have hxPage : x / BackingStore.pageSize = page := by
      unfold x
      by_cases h : addr ≤ page * BackingStore.pageSize
      · rw [Nat.max_eq_right h, Nat.mul_div_cancel _ (by decide)]
      · rw [Nat.max_eq_left (by omega)]
        have h1 : page ≤ addr / BackingStore.pageSize := by
          unfold BackingStore.pageSize at h ⊢; omega
        omega
    obtain ⟨pm, pb, hmap, _, hkind, _, _⟩ := hbss x (by
      have := hSub (x - addr) (by omega)
      rwa [Nat.add_sub_of_le hxGe] at this)
    unfold KernelData.copyFilePage
    simp only [hsp, Option.bind_some]
    unfold AddressSpace.copyFilePage
    have hmp : sp.mapping? page = some pm := by
      simpa [AddressSpace.mappingAt?, hxPage] using hmap
    simp [hmp, hkind]
  unfold KernelData.copyFilePages
  split
  · rfl
  · rename_i hne0
    have hgo : ∀ n page, addr / BackingStore.pageSize ≤ page →
        page + n ≤ (addr + len - 1) / BackingStore.pageSize + 1 →
        KernelData.copyFilePages.go ⟨0⟩ k page n = k := by
      intro n
      induction n with
      | zero => intro page _ _; rfl
      | succ n ih =>
        intro page hlo hhi
        simp only [KernelData.copyFilePages.go]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rw [hCopyNone page hlo (by omega) (by simpa using hne0)]
              exact ih (page + 1) (by omega) (by omega)
    have hSpan : BackingStore.pagesSpanned addr len =
        (addr + len - 1) / BackingStore.pageSize - addr / BackingStore.pageSize + 1 := by
      unfold BackingStore.pagesSpanned; simp [hne0]
    exact hgo _ _ (Nat.le_refl _) (by
      rw [hSpan]
      change addr / BackingStore.pageSize +
        ((addr + len - 1) / BackingStore.pageSize - addr / BackingStore.pageSize + 1) ≤ _
      dsimp only [KernelData.pageSize, BackingStore.pageSize]; omega)

private theorem writeByte_read_omit_at {sp : AddressSpace} {b : BackingStore} {x pb off : Nat}
    {v : UInt8} (homit : VM.backingPage sp x ≠ some pb) (hoff : off < BackingStore.pageSize) :
    (sp.writeByte b x v).read pb off = b.read pb off := by
  unfold AddressSpace.writeByte
  cases res : sp.resolve x with
  | none => rfl
  | some tup =>
    rcases tup with ⟨m, p, o⟩
    unfold AddressSpace.resolve at res
    cases mapped : sp.mappingAt? x with
    | none => simp [mapped] at res
    | some mapping =>
      cases backed : mapping.backing with
      | none => simp [mapped, backed] at res
      | some bp =>
        simp only [mapped, backed, Option.bind_some] at res
        obtain ⟨_, rfl, rfl⟩ := res
        have hne : p ≠ pb := fun eq => homit (by simp [VM.backingPage, mapped, backed, eq])
        have ho : x % BackingStore.pageSize < BackingStore.pageSize := Nat.mod_lt _ (by decide)
        simpa [hne] using LinuxUserProofs.Memory.read_write b p (x % BackingStore.pageSize) pb off v ho hoff

private theorem writeBytes_read_omit_range {sp : AddressSpace} {b b' : BackingStore}
    {addr pb off : Nat} {bytes : List UInt8}
    (homit : ∀ i < bytes.length, VM.backingPage sp (addr + i) ≠ some pb) (hoff : off < BackingStore.pageSize)
    (hw : sp.writeBytes b addr bytes = some b') :
    b'.read pb off = b.read pb off := by
  unfold AddressSpace.writeBytes at hw
  simp only [Option.bind_eq_bind, guard] at hw
  split at hw
  · simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hw
    subst hw
    have fold : ∀ (l : List (UInt8 × Nat)), (∀ e ∈ l, e ∈ bytes.zipIdx) → ∀ (acc : BackingStore),
        (l.foldl (fun acc (byte, i) => sp.writeByte acc (addr + i) byte) acc).read pb off = acc.read pb off := by
      intro l
      induction l with
      | nil => intro _ acc; rfl
      | cons e rest ih =>
        intro hl acc
        rw [List.foldl_cons, ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))]
        rcases e with ⟨byte, i⟩
        exact writeByte_read_omit_at (homit i (List.mem_zipIdx' (hl _ List.mem_cons_self)).1) hoff
    exact fold _ (fun _ h => h) b
  · simp [failure] at hw

/-- `bss_copyToUser_rel` with the extra frame: only pages backing the written BSS bytes change. -/
theorem bss_copyToUser_krel {k u : KernelData} {buf count addr : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady k) (written : k.copyToUser addr bytes = some u)
    (hSub : ∀ i < bytes.length, Pid1BssAddress (addr + i))
    (hIn : ∀ i < bytes.length, ∃ j < count, addr + i = buf + j) :
    KRel buf count k u ∧ u.tasks = k.tasks ∧ u.current = k.current := by
  obtain ⟨rel, ht, hc⟩ := bss_copyToUser_rel (buf := buf) (count := count) ready written hSub hIn
  refine ⟨⟨rel, ?_⟩, ht, hc⟩
  obtain ⟨t, htk, tsp⟩ := ready.task
  obtain ⟨sp, hsp, _, _⟩ := ready.space
  have hCopyId := bss_copyFilePages_id (len := bytes.length) ready hSub
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, hcurT, spMid, hcurSp, b', hw, rfl⟩ := written
  have hcurT' : k.task? pid1 = some task := by simpa [KernelData.currentTask?, ready.cur] using hcurT
  obtain rfl := Option.some.inj (htk.symm.trans hcurT')
  rw [tsp, hCopyId] at hcurSp hw ⊢
  have hspEq : k.space? ⟨0⟩ = some spMid := by
    simpa [KernelData.currentSpace?, KernelData.currentTask?, ready.cur, htk, tsp] using hcurSp
  refine ⟨rfl, fun _ h => h, fun p hp off hoff => ?_, fun _ sock _ q h1 h2 => ⟨sock, q, h1, h2⟩⟩
  exact writeBytes_read_omit_range (fun i hi => hp _ hspEq (addr + i) (hSub i hi)) hoff hw


/-- Every BSS subrange `[a, a + len) ⊆ [0x408000, 0x554728)` is completely write-accessible in
PID 1's space `⟨0⟩`, so `accessiblePrefix` equals `len` and `checkStackGrowthFor` never grows. -/
private theorem bss_accessiblePrefix {sp : AddressSpace} {b : BackingStore}
    (hBss : ∀ x, Pid1BssAddress x → ∃ mp pb, sp.mappingAt? x = some mp ∧
      mp.backing = some pb ∧ mp.permissions.write = true ∧ pb < b.nextPage)
    {a len : Nat} (hIn : ∀ i < len, Pid1BssAddress (a + i)) :
    sp.accessiblePrefix b .write a len = len := by
  unfold AddressSpace.accessiblePrefix
  by_cases h0 : len = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hGo : ∀ pages last, a ≤ last → last < a + len →
        pages = (a + len - 1) / BackingStore.pageSize - last / BackingStore.pageSize + 1 →
        AddressSpace.accessiblePrefix.go sp b .write a len last pages = a + len := by
      intro pages
      induction pages with
      | zero => intro last _ _ hP; omega
      | succ p ih =>
        intro last hlo hlt hP
        unfold AddressSpace.accessiblePrefix.go
        obtain ⟨mp, pb, hmap, hback, hwr, hpb⟩ := hBss last (by
          have := hIn (last - a) (by omega)
          rwa [Nat.add_sub_of_le hlo] at this)
        have hmap' : sp.mapping? (last / BackingStore.pageSize) = some mp := by
          simpa [AddressSpace.mappingAt?] using hmap
        have hperm : mp.kernelAllows .write = true := by
          simp [AddressSpace.Mapping.kernelAllows, AddressSpace.Mapping.present, AddressSpace.Permissions.allows, hback, hwr]
        have halloc : Option.any b.allocated (some pb) = true := by
          simp [Option.any, BackingStore.allocated, hpb]
        simp only [hmap', hperm, hback, halloc, Bool.and_self, ↓reduceIte]
        by_cases hEnd : min (a + len) ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) = a + len
        · rw [hEnd]
          have hp0 : p = 0 := by
            have hle : a + len ≤ (last / BackingStore.pageSize + 1) * BackingStore.pageSize := by omega
            have hdiv : (a + len - 1) / BackingStore.pageSize ≤ last / BackingStore.pageSize := by
              unfold BackingStore.pageSize at hle ⊢; omega
            omega
          subst hp0
          rfl
        · have hnext : min (a + len) ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) =
              (last / BackingStore.pageSize + 1) * BackingStore.pageSize := by omega
          rw [hnext]
          apply ih
          · unfold BackingStore.pageSize; omega
          · omega
          · have hdiv1 : ((last / BackingStore.pageSize + 1) * BackingStore.pageSize) / BackingStore.pageSize =
                last / BackingStore.pageSize + 1 := Nat.mul_div_cancel _ (by decide)
            have hltDiv : last / BackingStore.pageSize < (a + len - 1) / BackingStore.pageSize := by
              have : (last / BackingStore.pageSize + 1) * BackingStore.pageSize ≤ a + len - 1 := by omega
              unfold BackingStore.pageSize at this ⊢; omega
            rw [hdiv1]; omega
    have hSpan : BackingStore.pagesSpanned a len = (a + len - 1) / BackingStore.pageSize - a / BackingStore.pageSize + 1 := by
      unfold BackingStore.pagesSpanned; simp
    rw [hSpan, hGo _ a (Nat.le_refl a) (by omega) rfl]; omega


private theorem take_nonempty {msg : List UInt8} {m : Nat} (short : m ≠ 0) (fits : m ≤ msg.length) :
    (msg.take m).length = m ∧ (msg.take m).isEmpty = false := by
  have len : (msg.take m).length = m := by simp only [List.length_take]; omega
  refine ⟨len, ?_⟩
  cases h : (msg.take m).isEmpty
  · rfl
  · rw [List.isEmpty_iff.mp h] at len
    exact absurd len.symm (by simpa using short)

private theorem queueCopied_bssRel {id peer q msg it ctx last rest after buf count}
    (copies : QueueCopied id peer q msg it ctx last rest after)
    (ready : BssSpaceReady ctx.kernel)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i)) (hpeer : PeerAt ctx.kernel id peer) :
    KRel buf count ctx.kernel after.kernel ∧ after.kernel.tasks = ctx.kernel.tasks ∧
      after.kernel.current = ctx.kernel.current := by
  have hRange : ∀ c r, 0 < r → c + r ≤ count → buf + c + r ≤ AddressSpace.userAddressLimit := by
    intro c r hpos hle
    have hEnd := hBss (count - 1) (by omega)
    unfold Pid1BssAddress at hEnd
    change buf + c + r ≤ 2^47 - 4096; omega
  cases copies with
  | copy short answers copy =>
    rw [hBuf] at copy
    obtain ⟨len, nonempty⟩ := take_nonempty (msg := msg) short (Nat.min_le_right ..)
    have hCopy := scalar_scatter_copy (by rw [len]; exact Nat.min_le_left ..)
      (hRange _ _ (by omega) hCap) nonempty copy
    rw [List.take_take, Nat.min_self] at hCopy
    obtain ⟨relC, htC, hcC⟩ := bss_copyToUser_krel (buf := buf) (count := count) ready hCopy
      (fun i hi => by
        have := hBss (it.completed + i) (by rw [len] at hi; have := Nat.min_le_left it.remaining msg.length; omega)
        rwa [← Nat.add_assoc] at this)
      (fun i hi => ⟨it.completed + i, by rw [len] at hi; have := Nat.min_le_left it.remaining msg.length; omega,
        Nat.add_assoc ..⟩)
    exact ⟨relC.trans (.of_queuedState (relC.peerAt hpeer)),
      by rw [queuedState, KernelData.modifySocket, htC],
      by rw [queuedState, KernelData.modifySocket, hcC]⟩

private theorem queueFault_bssRel {id peer q msg it ctx copied last rest after buf count}
    (fault : QueueFault id peer q msg it ctx copied last rest after)
    (ready : BssSpaceReady ctx.kernel)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i)) (hpeer : PeerAt ctx.kernel id peer) :
    KRel buf count ctx.kernel after.kernel ∧ after.kernel.tasks = ctx.kernel.tasks ∧
      after.kernel.current = ctx.kernel.current := by
  have hRange : ∀ c r, 0 < r → c + r ≤ count → buf + c + r ≤ AddressSpace.userAddressLimit := by
    intro c r hpos hle
    have hEnd := hBss (count - 1) (by omega)
    unfold Pid1BssAddress at hEnd
    change buf + c + r ≤ 2^47 - 4096; omega
  cases fault with
  | fault short zero failed =>
    rw [hBuf] at failed
    obtain ⟨len, nonempty⟩ := take_nonempty (msg := msg) short (Nat.min_le_right ..)
    have hCopy := scalar_scatter_copy (by rw [len]; exact Nat.min_le_left ..)
      (hRange _ _ (by omega) hCap) nonempty failed
    rw [List.take_zero] at hCopy
    exact bss_copyToUser_krel (buf := buf) (count := count) ready hCopy
      (fun i hi => absurd hi (by simp)) (fun i hi => absurd hi (by simp))

private theorem vsock_receive_bssRel {ctx it id sock peer q out after buf count}
    (conn : Connected ctx it id sock peer q) (ready : BssSpaceReady ctx.kernel)
    (resuming : Bool)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i))
    (ran : (Vsock.receive it resuming).run ctx = .ok (out, after)) :
    KRel buf count ctx.kernel after.kernel := by
  by_cases queuedPath : (!resuming && q.closing) = false ∧
      (!resuming && sock.shutdown.read) = false ∧ it.remaining ≠ 0 ∧ q.received.isEmpty = false
  · rcases receive_queue_cases conn resuming queuedPath.1 queuedPath.2.1 queuedPath.2.2.1 queuedPath.2.2.2 ran with
      ⟨_, _, copies, _⟩ | ⟨_, _, _, fault, _⟩
    · exact (queueCopied_bssRel copies ready hBuf hCap hBss ⟨sock, q, conn.socket, conn.connection⟩).1
    · exact (queueFault_bssRel fault ready hBuf hCap hBss ⟨sock, q, conn.socket, conn.connection⟩).1
  · unfold Vsock.receive at ran
    change (vsockHeld it.file >>= _).run ctx = _ at ran
    rw [StateT.run_bind, conn.held, ok_bind] at ran
    dsimp only at ran
    split at ran
    · cases ran; exact .refl _ _ _
    split at ran
    · cases ran; exact .refl _ _ _
    split at ran
    · split at ran
      · cases ran; exact .refl _ _ _
      · change ((if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run ctx = _ at ran
        split at ran
        · cases ran; exact .refl _ _ _
        · obtain ⟨t, mid, htk, rest⟩ := Contracts.Attempt.run_bind_ok ran
          obtain ⟨rfl, hcur⟩ := Contracts.Attempt.getCurrentTask_run htk
          change ((if t.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at rest
          split at rest
          · cases rest; exact .refl _ _ _
          · obtain ⟨rfl, tid, t0, en, hcur0, hfound0, _, hwr⟩ := Contracts.Attempt.block_run_frame rest
            obtain rfl : tid = pid1 := Option.some.inj (hcur0.symm.trans ready.cur)
            rw [hwr]
            exact .of_setTask_pid1 _ _ _ t0 _ hfound0 rfl rfl
    · exact (queuedPath ⟨by simp_all, by simp_all, by simp_all, by simp_all⟩).elim


private def NotGrewStack : Stop → Prop
  | .input (.grewStack ..) => False
  | _ => True

private theorem modifyCurrentTask_not_grew {f : Task → Task} {ctx : Context} {st : Stop}
    (h : (modifyCurrentTask f).run ctx = .error st) : NotGrewStack st := by
  unfold modifyCurrentTask getCurrent getCurrentTask modifyKernel setKernel at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · simp only [StateT.run_pure, pure_bind] at h
    split at h
    · simp only [StateT.run_pure, StateT.run_modify, pure_bind] at h; cases h
    · cases h; trivial
  · cases h; trivial

private theorem readAnswer_no_grewStack (ctx : Context) (stop : Stop)
    (err : readAnswer.run ctx = .error stop) : NotGrewStack stop := by
  unfold readAnswer at err
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at err
  cases h : ctx.answers with
  | nil =>
    rw [h] at err
    simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at err
    cases err; trivial
  | cons a tl =>
    rw [h] at err
    simp only [StateT.run, set, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      Functor.map, StateT.map, Except.map] at err
    cases err

private theorem checkShortCopyFault_no_grewStack (cnt reach : Nat) (ctx : Context) (stop : Stop)
    (err : (checkShortCopyFault cnt reach).run ctx = .error stop) : NotGrewStack stop := by
  unfold checkShortCopyFault at err
  split at err
  · cases hr : readAnswer.run ctx with
    | error st =>
      simp only [StateT.run_bind, hr] at err
      cases err; exact readAnswer_no_grewStack ctx _ hr
    | ok pair =>
      obtain ⟨ans, mid⟩ := pair
      simp only [StateT.run_bind, hr, ok_bind] at err
      cases ans <;> repeat' first | (cases err; trivial) | split at err | contradiction
  · cases err

private theorem checkUserAccess_bss_no_grewStack {ctx : Context} {addr len : Nat}
    (ready : BssSpaceReady ctx.kernel) (hIn : ∀ i < len, Pid1BssAddress (addr + i))
    {stop : Stop} (err : (checkUserAccess .write addr len).run ctx = .error stop) :
    NotGrewStack stop := by
  obtain ⟨t, ht, tsp⟩ := ready.task
  obtain ⟨sp, hsp, hbss, _⟩ := ready.space
  have hcurT : ctx.kernel.currentTask? = some t := by
    simp [KernelData.currentTask?, ready.cur, ht]
  unfold checkUserAccess checkUserAccessFor at err
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hcurT, tsp] at err
  split at err
  · cases err; trivial
  · have hAcc : sp.accessiblePrefix ctx.kernel.backing .write addr len = len :=
      bss_accessiblePrefix (fun x hx => by
        obtain ⟨pm, pb, h1, h2, _, h3, h4⟩ := hbss x hx
        exact ⟨pm, pb, h1, h2, h3, h4⟩) hIn
    change ((do
      let context ← get
      let kernel := context.kernel
      let some space := kernel.space? t.space | return
      if space.accessiblePrefix kernel.backing .write addr len == len then return
      let .grows start count _ _ := StackGrowth.accessOutcome kernel t.space
          ((kernel.limits? t).getD {}) .write addr len
        | return
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (t.space, start + count)
      if failed.contains stack then return
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack t.space.val start count (← get).answers.length))
      modify fun context => { context with failedGrowths := some (stack :: failed) } : SysM Unit)).run ctx = .error stop at err
    simp only [StateT.run_bind, StateT.run_get, pure_bind, tsp, hsp, hAcc, beq_self_eq_true, ↓reduceIte] at err
    cases err

private theorem writeUserBytesEnd_bss_no_grewStack {ctx : Context} {addr : BitVec 64}
    {bytes : List UInt8} {n : Nat}
    (ready : BssSpaceReady ctx.kernel)
    (hIn : ∀ i < bytes.length, Pid1BssAddress (addr.toNat + i))
    (hRange : addr.toNat + bytes.length ≤ AddressSpace.userAddressLimit)
    {stop : Stop} (err : (writeUserBytesEnd addr bytes n true).run ctx = .error stop) :
    NotGrewStack stop := by
  have hStart : addr.toNat ≤ Memory.Range.taskSize := by
    have : AddressSpace.userAddressLimit ≤ Memory.Range.taskSize := by decide
    omega
  have hGood : AddressSpace.isUserRange addr.toNat bytes.length = true := by
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hStart, by omega⟩
  have hMin : min bytes.length (Memory.Range.taskSize - addr.toNat) = bytes.length := by
    have : AddressSpace.userAddressLimit ≤ Memory.Range.taskSize := by decide
    omega
  unfold writeUserBytesEnd at err
  simp only [hStart, hGood, hMin, decide_true, Bool.not_true, Bool.false_or, Bool.and_true, ite_true] at err
  cases hc : (checkUserAccess .write addr.toNat bytes.length).run ctx with
  | error st =>
    simp only [StateT.run_bind, hc] at err
    cases err; exact checkUserAccess_bss_no_grewStack ready hIn hc
  | ok pair =>
    obtain ⟨_, mid⟩ := pair
    simp only [StateT.run_bind, hc, ok_bind, StateT.run_get, pure_bind] at err
    cases hs : getAddressSpace.run mid with
    | error st =>
      simp only [StateT.run_bind, hs] at err
      cases err
      unfold getAddressSpace at hs
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hs
      split at hs <;> cases hs; trivial
    | ok pair2 =>
      obtain ⟨sp, mid2⟩ := pair2
      simp only [StateT.run_bind, hs, ok_bind] at err
      have hNotGt : ¬ (addr.toNat > Memory.Range.taskSize) := Nat.not_lt_of_ge hStart
      simp only [hNotGt, hGood, decide_false, Bool.not_true, Bool.and_false, Bool.or_self,
        Bool.false_eq_true, ite_false] at err
      by_cases hgt : n > bytes.length
      · simp only [hgt, decide_true, ite_true, StateT.run_bind, StateT.run, throw, throwThe,
          MonadExceptOf.throw, StateT.lift, Function.comp] at err
        cases err; trivial
      · simp only [hgt, decide_false, Bool.false_eq_true, ite_false] at err
        cases hcp : mid.kernel.copyToUser addr.toNat (List.take n bytes) with
        | none =>
          rw [hcp] at err
          simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at err
          cases err; trivial
        | some copied =>
          rw [hcp] at err
          cases hf : (checkShortCopyFault n (sp.accessiblePrefix mid.kernel.backing .write addr.toNat bytes.length)).run mid2 with
          | error st =>
            simp only [StateT.run_bind, hf] at err
            cases err; exact checkShortCopyFault_no_grewStack _ _ mid2 _ hf
          | ok pair3 =>
            obtain ⟨_, mid3⟩ := pair3
            simp only [StateT.run_bind, hf, ok_bind, setKernel, modify, modifyGet,
              MonadStateOf.modifyGet, StateT.modifyGet, StateT.run_pure, pure_bind] at err
            cases err

private theorem scatterWithCount_bss_no_grewStack {ctx : Context} {a len n : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady ctx.kernel) (fits : bytes.length ≤ len)
    (hBss : ∀ i < len, Pid1BssAddress (a + i))
    {stop : Stop} (err : (scatterWithCount [⟨a, len⟩] bytes n).run ctx = .error stop) :
    NotGrewStack stop := by
  cases empty : bytes.isEmpty with
  | true =>
    have := List.isEmpty_iff.mp empty; subst this
    unfold scatterWithCount at err; cases err
  | false =>
    have pos : bytes.length ≠ 0 := by simpa using empty
    have hRange : a + len ≤ AddressSpace.userAddressLimit := by
      have hEnd := hBss (len - 1) (by omega)
      unfold Pid1BssAddress at hEnd
      change a + len ≤ 2^47 - 4096; omega
    have lo : a < 2^64 := by change a + len ≤ 140737488351232 at hRange; omega
    have cast : (BitVec.ofNat 64 a).toNat = a := by simp [Nat.mod_eq_of_lt lo]
    rw [scatter_single fits empty] at err
    exact writeUserBytesEnd_bss_no_grewStack ready
      (fun i hi => by rw [cast]; exact hBss i (by omega)) (by rw [cast]; omega) err

private theorem readCount_no_grewStack (ctx : Context) (stop : Stop)
    (err : readCount.run ctx = .error stop) : NotGrewStack stop := by
  unfold readCount at err
  cases hr : readAnswer.run ctx with
  | error st =>
    simp only [StateT.run_bind, hr] at err
    cases err; exact readAnswer_no_grewStack ctx _ hr
  | ok pair =>
    obtain ⟨ans, mid⟩ := pair
    simp only [StateT.run_bind, hr, ok_bind] at err
    cases ans <;> first | (cases err; trivial) | (dsimp only at err; cases err; trivial) | (dsimp only at err; cases err)

/-- The pipe copy (`Contracts.Sink.scatterRead`) into PID 1's BSS stops only quietly: never by
growing a stack. -/
private theorem scatter_bss_no_grewStack {ctx : Context} {a len : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady ctx.kernel) (fits : bytes.length ≤ len)
    (hBss : ∀ i < len, Pid1BssAddress (a + i))
    {stop : Stop} (err : (Contracts.Sink.scatterRead [⟨a, len⟩] bytes).run ctx = .error stop) :
    NotGrewStack stop := by
  unfold Contracts.Sink.scatterRead at err
  rw [StateT.run_bind] at err
  cases hr : readCount.run ctx with
  | error st => rw [hr] at err; cases err; exact readCount_no_grewStack ctx _ hr
  | ok pair =>
    obtain ⟨c, mid⟩ := pair
    obtain ⟨later, _, rfl⟩ := readCount_run hr
    rw [hr, ok_bind, StateT.run_bind] at err
    cases hs : (scatterWithCount [⟨a, len⟩] bytes c).run {ctx with answers := later} with
    | error st =>
      have hd : (discard (scatterWithCount [⟨a, len⟩] bytes c)).run {ctx with answers := later} = .error st := by
        change StateT.run ((fun _ => PUnit.unit) <$> _) _ = _
        rw [StateT.run_map, hs]; rfl
      rw [hd] at err; cases err
      exact scatterWithCount_bss_no_grewStack (ctx := {ctx with answers := later}) ready fits hBss hs
    | ok pair2 =>
      rw [Contracts.Sink.discard_run hs, ok_bind, StateT.run_bind] at err
      by_cases bounded : c ≤ bytes.length
      · rw [Contracts.Sink.ofCount_run bounded] at err; cases err
      · rw [Contracts.Sink.ofCount_run_over bounded] at err; cases err; trivial

private theorem vsock_receive_bss_no_grewStack {ctx it id sock peer q buf count}
    (conn : Connected ctx it id sock peer q) (ready : BssSpaceReady ctx.kernel)
    (resuming : Bool)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i))
    {stop : Stop} (err : (Vsock.receive it resuming).run ctx = .error stop) :
    NotGrewStack stop := by
  unfold Vsock.receive at err
  change (vsockHeld it.file >>= _).run ctx = _ at err
  rw [StateT.run_bind, conn.held, ok_bind] at err
  dsimp only at err
  split at err
  · cases err
  split at err
  · cases err
  split at err
  · split at err
    · cases err
    · change ((if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run ctx = _ at err
      split at err
      · cases err
      · cases hg : getCurrentTask.run ctx with
        | error st =>
          simp only [StateT.run_bind, hg] at err; cases err
          unfold getCurrentTask at hg; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hg
          split at hg <;> cases hg; trivial
        | ok pair =>
          obtain ⟨t, mid⟩ := pair
          simp only [StateT.run_bind, hg, ok_bind] at err
          split at err
          · cases err
          · unfold block getSyscallEntry at err
            simp only [StateT.run_bind, StateT.run_get, pure_bind] at err
            cases hg2 : getCurrentTask.run mid with
            | error st =>
              simp only [hg2] at err; cases err
              unfold getCurrentTask at hg2; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hg2
              split at hg2 <;> cases hg2; trivial
            | ok pair2 =>
              obtain ⟨t2, mid2⟩ := pair2
              simp only [hg2, ok_bind] at err
              cases ht2 : t2.phase with
              | syscall _ =>
                rw [ht2] at err
                simp only [StateT.run_bind, StateT.run_pure, pure_bind, ok_bind] at err
                unfold modifyCurrentTask getCurrent getCurrentTask at err
                simp only [StateT.run_bind, StateT.run_get, pure_bind] at err
                cases hmc : mid2.kernel.current with
                | none =>
                  rw [hmc] at err
                  simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at err
                  cases err; trivial
                | some cid =>
                  rw [hmc] at err
                  simp only [StateT.run_bind, StateT.run_pure, ok_bind, StateT.run_get, pure_bind,
                    KernelData.currentTask?, hmc, Option.bind_some] at err
                  cases hmt : mid2.kernel.task? cid with
                  | none =>
                    rw [hmt] at err
                    simp only [StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at err
                    cases err; trivial
                  | some tk =>
                    rw [hmt] at err
                    simp only [modifyKernel, StateT.run_bind, StateT.run_pure, ok_bind, StateT.run,
                      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure] at err
                    cases err
              | _ =>
                rw [ht2] at err
                simp only [StateT.run_bind, StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at err
                cases err; trivial
  · -- A nonempty queue: the reply's count, one scatter, then the queue update or a quiet stop.
    rw [StateT.run_bind] at err
    cases hr : readCount.run ctx with
    | error st => rw [hr] at err; cases err; exact readCount_no_grewStack ctx _ hr
    | ok pair =>
      obtain ⟨c, mid⟩ := pair
      obtain ⟨later, _, rfl⟩ := readCount_run hr
      rw [hr, ok_bind] at err
      split at err
      · cases err; trivial
      · rw [StateT.run_bind] at err
        cases hs : (scatterWithCount it.buffers (q.received.take (min it.remaining q.received.length)) c).run
            {ctx with answers := later} with
        | error st =>
          rw [hs] at err; cases err
          rw [hBuf] at hs
          exact scatterWithCount_bss_no_grewStack (ctx := {ctx with answers := later}) ready
            (by simp only [List.length_take]; omega)
            (fun i hi => by
              have := hBss (it.completed + i) (by omega)
              rwa [← Nat.add_assoc] at this) hs
        | ok pair2 =>
          rw [hs, ok_bind] at err
          dsimp only at err
          split at err
          · cases err
          · split at err
            · split at err <;> (cases err; trivial)
            · split at err <;> cases err

private theorem transfer_receive_bss_no_grewStack {ctx it id sock peer q buf count}
    (conn : Connected ctx it id sock peer q)
    (ready : BssSpaceReady ctx.kernel)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i))
    {stop : Stop} (err : (Transfer.receive it).run ctx = .error stop) :
    NotGrewStack stop := by
  obtain ⟨opened, file, target⟩ := conn.file
  have held : (heldSocket it.file).run ctx = .ok ((id, sock), ctx) := by
    simp only [heldSocket, StateT.run_bind, StateT.run_get, pure_bind, file, target,
      OpenTarget.testSocket, conn.socket, StateT.run_pure]
    rfl
  unfold Transfer.receive at err
  rw [StateT.run_bind, held, ok_bind] at err
  dsimp only at err
  split at err
  · cases err; trivial
  · exact vsock_receive_bss_no_grewStack conn ready false hBuf hCap hBss err

private theorem transfer_receive_bssRel {ctx it id sock peer q out last buf count}
    (conn : Connected ctx it id sock peer q)
    (ready : BssSpaceReady ctx.kernel)
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i))
    (run : (Transfer.receive it).run ctx = .ok (out, last)) :
    KRel buf count ctx.kernel last.kernel ∧
      ReadTaskEffect (· = .socket (.vsock (.receive it))) ctx.kernel last.kernel out := by
  obtain ⟨opened, file, target⟩ := conn.file
  have held : (heldSocket it.file).run ctx = .ok ((id, sock), ctx) := by
    simp only [heldSocket, StateT.run_bind, StateT.run_get, pure_bind, file, target,
      OpenTarget.testSocket, conn.socket, StateT.run_pure]
    rfl
  unfold Transfer.receive at run
  rw [StateT.run_bind, held, ok_bind] at run
  dsimp only at run
  split at run
  · cases run
  · exact ⟨vsock_receive_bssRel conn ready false hBuf hCap hBss run,
      (receive_checked conn false run).1.2⟩

private theorem read_execute_bss_no_grewStack {ctx : Context} {args : Read.Arguments}
    (socket : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (ready : BssSpaceReady ctx.kernel)
    (hBss : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i))
    {stop : Stop} (err : (Read.execute args).run ctx = .error stop) :
    NotGrewStack stop := by
  obtain ⟨table, entry, opened, id, sock, peer, q, tableAt, fd, file, target, found, connected⟩ := socket
  let d : DescriptorContext ctx.kernel table := ⟨args.descriptor.toNat, entry, opened, fd, file⟩
  have lookup := LinuxUserProofs.VM.descriptorContext_run ctx.kernel table args.descriptor.toNat entry opened ctx fd file
  have tab : getFileTable.run ctx = .ok (table, ctx) := by simp [getFileTable, StateT.run_bind, tableAt]; rfl
  simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, tab, ok_bind] at err
  cases spaceAt : ctx.kernel.currentSpace? with
  | none =>
    have noSpace : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace, StateT.run_bind, StateT.run_get, pure_bind, spaceAt]; rfl
    rw [noSpace] at err; cases err; trivial
  | some space =>
    have spaceRead : getAddressSpace.run ctx = .ok (space, ctx) := by
      simp [getAddressSpace, StateT.run_bind, spaceAt]; rfl
    rw [spaceRead, ok_bind] at err
    change (descriptorContext? ctx.kernel table args.descriptor.toNat).run ctx = .ok (some d, ctx) at lookup
    simp only [lookup, ok_bind] at err
    change d.openFile.target = .socket id at target
    by_cases readable : d.openFile.Readable
    · by_cases range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
      · have checked : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.ok ⟨⟨readable⟩, range⟩, ctx) := by
          simp [checkRead, OpenFile.readable?, readable, transferSupport, target, range]; rfl
        simp only [StateT.run_bind, checked, ok_bind, FileOperations.read] at err
        split at err <;> simp_all only [reduceCtorEq]
        split at err
        · cases err
        · let it := Stream.scalar entry.openFileId (Message.effectiveFlags opened 0) args.buffer
              (min args.count.toNat maxRwCount)
          have stream : Connected ctx it id sock peer q := ⟨⟨opened, file, by assumption⟩, found, connected⟩
          exact transfer_receive_bss_no_grewStack stream ready
            (by simp [it, Stream.scalar]) (by simp [it, Stream.scalar]; exact Nat.min_le_left ..) hBss err
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result, ctx) := by
          simp [checkRead, OpenFile.readable?, readable, transferSupport, target, range]; rfl
        simp only [StateT.run_bind, bad, ok_bind] at err; cases err
    · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result, ctx) := by simp [checkRead, OpenFile.readable?, readable]; rfl
      simp only [StateT.run_bind, bad, ok_bind] at err; cases err

private theorem read_execute_bssRel {ctx last : Context} {args : Read.Arguments} {out}
    (socket : ConnectedReadFd ctx.kernel args.descriptor.toNat)
    (ready : BssSpaceReady ctx.kernel)
    (hBss : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i))
    (run : (Read.execute args).run ctx = .ok (out, last)) :
    KRel args.buffer.toNat args.count.toNat ctx.kernel last.kernel ∧
      ReadTaskEffect (fun w => ∃ it, w = .socket (.vsock (.receive it)) ∧ ∃ table entry,
        ctx.kernel.currentFileTable? = some table ∧ table.descriptors.get? args.descriptor.toNat = some entry ∧
        it.file = entry.openFileId) ctx.kernel last.kernel out := by
  obtain ⟨table, entry, opened, id, sock, peer, q, tableAt, fd, file, target, found, connected⟩ := socket
  let d : DescriptorContext ctx.kernel table := ⟨args.descriptor.toNat, entry, opened, fd, file⟩
  have lookup := LinuxUserProofs.VM.descriptorContext_run ctx.kernel table args.descriptor.toNat entry opened ctx fd file
  have tab : getFileTable.run ctx = .ok (table, ctx) := by simp [getFileTable, StateT.run_bind, tableAt]; rfl
  simp only [Read.execute, StateT.run_bind, StateT.run_get, pure_bind, tab, ok_bind] at run
  cases spaceAt : ctx.kernel.currentSpace? with
  | none =>
    have noSpace : getAddressSpace.run ctx = .error .currentSpaceMissing := by
      simp [getAddressSpace, StateT.run_bind, StateT.run_get, pure_bind, spaceAt]; rfl
    rw [noSpace] at run; cases run
  | some space =>
    have spaceRead : getAddressSpace.run ctx = .ok (space, ctx) := by
      simp [getAddressSpace, StateT.run_bind, spaceAt]; rfl
    rw [spaceRead, ok_bind] at run
    change (descriptorContext? ctx.kernel table args.descriptor.toNat).run ctx = .ok (some d, ctx) at lookup
    simp only [lookup, ok_bind] at run
    change d.openFile.target = .socket id at target
    by_cases readable : d.openFile.Readable
    · by_cases range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true
      · have checked : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.ok ⟨⟨readable⟩, range⟩, ctx) := by
          simp [checkRead, OpenFile.readable?, readable, transferSupport, target, range]; rfl
        simp only [StateT.run_bind, checked, ok_bind, FileOperations.read] at run
        split at run <;> simp_all only [reduceCtorEq]
        split at run
        · cases run; exact ⟨.refl _ _ _, .returned rfl⟩
        · let it := Stream.scalar entry.openFileId (Message.effectiveFlags opened 0) args.buffer
              (min args.count.toNat maxRwCount)
          have stream : Connected ctx it id sock peer q := ⟨⟨opened, file, by assumption⟩, found, connected⟩
          obtain ⟨rel, eff⟩ := transfer_receive_bssRel stream ready
            (by simp [it, Stream.scalar]) (by simp [it, Stream.scalar]; exact Nat.min_le_left ..) hBss run
          exact ⟨rel, eff.transport (.refl _) rfl (fun w eq => ⟨it, eq, table, entry,
            by first | exact tableAt | rfl, by first | exact fd | rfl, rfl⟩)⟩
      · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
            .ok (.error Errno.EFAULT.result, ctx) := by
          simp [checkRead, OpenFile.readable?, readable, transferSupport, target, range]; rfl
        simp only [StateT.run_bind, bad, ok_bind] at run; cases run; exact ⟨.refl _ _ _, .returned rfl⟩
    · have bad : (checkRead "read" d args.buffer.toNat args.count.toNat).run ctx =
          .ok (.error Errno.EBADF.result, ctx) := by simp [checkRead, OpenFile.readable?, readable]; rfl
      simp only [StateT.run_bind, bad, ok_bind] at run; cases run; exact ⟨.refl _ _ _, .returned rfl⟩

private theorem growingStacks_no_grew {α : Type} {body : SysM α} {ctx last : Context} {v : α}
    (noGrow : ∀ stop, body.run {ctx with failedGrowths := some []} = .error stop → NotGrewStack stop)
    (ran : (growingStacks body).run ctx = .ok (v, last)) :
    ∃ after, body.run {ctx with failedGrowths := some []} = .ok (v, after) ∧
      last = {after with failedGrowths := ctx.failedGrowths} := by
  unfold growingStacks at ran
  dsimp only [StateT.run] at ran
  conv at ran => lhs; whnf
  cases h : body.run {ctx with failedGrowths := some []} with
  | ok pair =>
    obtain ⟨val, after⟩ := pair
    rw [h] at ran
    cases ran
    exact ⟨after, rfl, rfl⟩
  | error stop =>
    rw [h] at ran
    have hng := noGrow stop h
    cases stop with
    | input inp =>
      cases inp with
      | grewStack _ _ _ _ => exact hng.elim
      | _ => cases ran
    | _ => cases ran

private theorem releaseUnheld_no_grewStack (space : AddressSpaceId) (ctx : Context) (stop : Stop)
    (err : (Driver.releaseUnheld space).run ctx = .error stop) : NotGrewStack stop := by
  have hRead : ∀ c st, LinuxUser.Kvm.ApicSlotDeletion.read.run c = .error st → NotGrewStack st := by
    intro c st h
    unfold LinuxUser.Kvm.ApicSlotDeletion.read readSucceedsOr at h
    cases hr : readAnswer.run c with
    | error est => simp only [StateT.run_bind, hr] at h; cases h; exact readAnswer_no_grewStack _ _ hr
    | ok pair =>
      obtain ⟨ans, mid⟩ := pair
      simp only [StateT.run_bind, hr, ok_bind] at h
      cases hso : ans.succeedsOr? Errno.ENOMEM with
      | none =>
        rw [hso] at h
        simp only [StateT.run_bind, StateT.run, throw, throwThe, MonadExceptOf.throw, StateT.lift] at h
        cases h; trivial
      | some b =>
        rw [hso] at h
        cases b <;> simp only [StateT.run_bind, StateT.run_pure, ok_bind] at h <;> cases h
  have hLoop : ∀ (ids : List KvmVmId) (acc : List KvmVmId) (c : Context) (st : Stop),
      ((do
        let failed ← forIn ids acc fun id failed => do
          let r ← LinuxUser.Kvm.ApicSlotDeletion.read
          if (match r with | .allocationFailed => true | _ => false) = true then
            pure (ForInStep.yield (id :: failed))
          else
            pure (ForInStep.yield failed)
        setKernel (ctx.kernel.releaseKvm space fun id => !failed.contains id) : SysM Unit)).run c = .error st →
      NotGrewStack st := by
    intro ids
    induction ids with
    | nil =>
      intro acc c st h
      simp only [List.forIn_nil, StateT.run_bind, StateT.run_pure, ok_bind, setKernel, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run] at h
      cases h
    | cons id tl ih =>
      intro acc c st h
      simp only [List.forIn_cons, StateT.run_bind] at h
      cases hr : LinuxUser.Kvm.ApicSlotDeletion.read.run c with
      | error est => simp only [hr] at h; cases h; exact hRead c _ hr
      | ok pair =>
        obtain ⟨res, mid⟩ := pair
        simp only [hr, ok_bind] at h
        cases res with
        | deleted => exact ih acc mid st h
        | allocationFailed => exact ih (id :: acc) mid st h
  unfold Driver.releaseUnheld LinuxUser.Kvm.releaseUnheld at err
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at err
  exact hLoop _ [] ctx stop err

/-! ### Steps of `resumeStep` that never ask for stack growth

lean-x86's `resumeStep` reads the interrupt answer with `readIfNext`, refuses an
interrupt for a signal-quiet task, and releases the wait's references with `foldlM`. Every step but
the resumed transfer is `NG`: none of its runs fails with `.grewStack`. -/

private theorem bss_bind_error {α β : Type} {a : SysM α} {f : α → SysM β} {ctx : Context} {err : Stop}
    (ran : (a >>= f).run ctx = .error err) :
    a.run ctx = .error err ∨ ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .error err := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error e => rw [first] at ran; cases ran; exact .inl rfl
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact .inr ⟨x, mid, rfl, ran⟩

private theorem bss_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context} {v : β}
    (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

private def NG {α : Type} (m : SysM α) : Prop :=
  ∀ (c : Context) (st : Stop), m.run c = .error st → NotGrewStack st

private theorem ng_run {α : Type} {m : SysM α} {c : Context} {st : Stop} (ng : NG m)
    (ran : m.run c = .error st) : NotGrewStack st := ng c st ran

private theorem ng_bind {α β : Type} {x : SysM α} {f : α → SysM β} (hx : NG x) (hf : ∀ a, NG (f a)) :
    NG (x >>= f) := by
  intro c st ran
  rcases bss_bind_error ran with h | ⟨a, mid, _, h⟩
  · exact hx c st h
  · exact hf a mid st h

private theorem ng_pure {α : Type} (v : α) : NG (Pure.pure v : SysM α) := fun _ _ h => by cases h
private theorem ng_get : NG (get : SysM Context) := fun _ _ h => by cases h
private theorem ng_getOf : NG (MonadStateOf.get : SysM Context) := fun _ _ h => by cases h
private theorem ng_modify (f : Context → Context) : NG (modify f : SysM PUnit) := by
  intro c st h
  first | cases h | (simp only [StateT.run_modify] at h; cases h)
private theorem ng_gap {α : Type} (m : String) : NG (throw (.gap m) : SysM α) :=
  fun _ _ h => by cases h; trivial
private theorem ng_invariant {α : Type} (m : String) : NG (throw (.invariant m) : SysM α) :=
  fun _ _ h => by cases h; trivial
private theorem ng_invalid {α : Type} : NG (throw (.input .invalid) : SysM α) :=
  fun _ _ h => by cases h; trivial
private theorem ng_discard {α : Type} {x : SysM α} (hx : NG x) : NG (discard x) :=
  ng_bind hx (fun _ => ng_pure PUnit.unit)
private theorem ng_answer : NG readAnswer := fun c st h => readAnswer_no_grewStack c st h
private theorem ng_changeTask (f : Task → Task) : NG (modifyCurrentTask f) :=
  fun _ _ h => modifyCurrentTask_not_grew h

local macro "ng_base" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ng_get
  | with_reducible exact ng_getOf
  | with_reducible exact ng_answer
  | with_reducible exact ng_discard ng_answer
  | with_reducible exact ng_changeTask _
  | with_reducible apply ng_pure
  | with_reducible apply ng_gap
  | with_reducible apply ng_invariant
  | with_reducible apply ng_invalid
  | with_reducible apply ng_modify
  | with_reducible refine ng_bind ?_ (fun _ => ?_)
  | split)

private theorem ng_task : NG getCurrentTask := by unfold getCurrentTask; repeat' ng_base
private theorem ng_released (k : KernelData) : NG (setReleased k) := by unfold setReleased; repeat' ng_base
private theorem ng_ifNext (a : Answer) : NG (readIfNext a) := by unfold readIfNext peekAnswer?; repeat' ng_base

local macro "ng_step" : tactic => `(tactic| first
  | with_reducible exact ng_task
  | with_reducible exact ng_released _
  | with_reducible exact ng_ifNext _
  | ng_base)

/-- An `if` whose taken branch throws a non-growth error. -/
private theorem bss_else_err {α β : Type} {c : Prop} [Decidable c] {err : Stop} {f : α → SysM β}
    {y : SysM β} {ctx : Context} {st : Stop} (hne : NotGrewStack err)
    (ran : (if c then (throw err : SysM α) >>= f else y).run ctx = .error st) :
    NotGrewStack st ∨ (¬ c ∧ y.run ctx = .error st) := by
  split at ran
  · rcases bss_bind_error ran with h1 | ⟨_, _, h1, _⟩
    · cases h1; exact .inl hne
    · cases h1
  · exact .inr ⟨‹_›, ran⟩

/-- `readIfNext` that reads nothing leaves the context. -/
private theorem bss_readIfNext_false {a : Answer} {c m : Context}
    (h : (readIfNext a).run c = .ok (false, m)) : m = c := by
  unfold readIfNext at h
  obtain ⟨x, m1, hx, rest⟩ := bss_bind_ok h
  have hm1 : m1 = c := by unfold peekAnswer? at hx; cases hx; rfl
  rw [hm1] at rest
  try dsimp only at rest
  split at rest
  · cases rest; rfl
  · obtain ⟨_, _, _, h2⟩ := bss_bind_ok rest
    cases h2

/-- The interrupt check of an interruptible wait that selects no interrupt leaves the context. -/
private theorem bss_answered_none {b : SysM Outcome} {c mid : Context}
    (ran : ((readIfNext .interrupt >>= fun v => if (!v) = true then pure none else pure (some b)) :
      SysM (Option (SysM Outcome))).run c = .ok (none, mid)) : mid = c := by
  obtain ⟨v, m1, hv, fin⟩ := bss_bind_ok ran
  cases v
  · have hm := bss_readIfNext_false hv
    split at fin
    · cases fin; exact hm
    · cases fin
  · split at fin
    · next h => simp at h
    · cases fin

set_option maxHeartbeats 1600000 in
private theorem resumeStep_bss_no_grewStack {ctx : Context} {task : Task} {entry : SyscallEntry}
    {it : SocketTransfer} {id sock peer q buf count}
    (found : ctx.kernel.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : ctx.kernel.current ≠ some pid1) (quiet : task.signalPending = false)
    (retained : DescriptorRetains ctx.kernel it.file)
    (conn : Connected ⟨resumeKernel ctx.kernel task entry, ctx.answers, ctx.events, ctx.failedGrowths, ctx.cpu⟩ it id sock peer q)
    (ready : BssSpaceReady (resumeKernel ctx.kernel task entry))
    (hBuf : it.buffers = [⟨buf + it.completed, it.remaining⟩])
    (hCap : it.completed + it.remaining ≤ count)
    (hBss : ∀ i < count, Pid1BssAddress (buf + i))
    {stop : Stop} (err : (withDriverReleaseOnCompletion pid1 (resumeStep pid1)).run ctx = .error stop) :
    NotGrewStack stop := by
  unfold withDriverReleaseOnCompletion at err
  simp only [StateT.run_bind, StateT.run_get, pure_bind, found] at err
  cases hstep : (resumeStep pid1).run ctx with
  | error st =>
    simp only [hstep] at err; cases err
    -- lean-x86: walk `resumeStep` to the resumed transfer; every other step is `NG`.
    have hRes0 : (waitOperations pid1 task entry (.socket (.vsock (.receive it)))).resume =
        .asCurrent (Vsock.resumeTransfer it false false) := rfl
    have hct : (resumeKernel ctx.kernel task entry).currentTask? = some {task with phase := .syscall entry} := by
      simp [KernelData.currentTask?, resumeKernel, task?_setTask]
    have quiet' : ({task with phase := .syscall entry} : LinuxUser.Task).signalPending = false := quiet
    have hRes : (Vsock.resumeTransfer it false false).run {ctx with kernel := resumeKernel ctx.kernel task entry} =
        (Vsock.receive it true).run {ctx with kernel := resumeKernel ctx.kernel task entry} := by
      unfold Vsock.resumeTransfer
      simp [StateT.run_bind, getCurrentTask, StateT.run_get, StateT.run_pure, pure_bind, hct, quiet']
    unfold resumeStep at hstep
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hstep
    rw [found] at hstep; dsimp only at hstep
    rw [blocked] at hstep; dsimp only at hstep
    rcases bss_else_err (by trivial) hstep with done | ⟨_, hstep⟩
    · exact done
    first | rw [hRes0] at hstep | simp only [hRes0] at hstep
    dsimp only at hstep
    rcases bss_bind_error hstep with hans | ⟨r, c0, ans, tail⟩
    · exact ng_run (by repeat' ng_step) hans
    cases r with
    | some bodyI =>
      dsimp only at tail
      rcases bss_else_err (by trivial) tail with done | ⟨hc, _⟩
      · exact done
      · exact (hc (by simp [quiet])).elim
    | none =>
      have hInt : (waitOperations pid1 task entry (.socket (.vsock (.receive it)))).interrupt =
          some (Vsock.resumeTransfer it false true) := rfl
      have hc0 : c0 = ctx := by
        first | rw [hInt] at ans | simp only [hInt] at ans
        try dsimp only at ans
        exact bss_answered_none ans
      rw [hc0] at tail
      dsimp only at tail
      rcases bss_else_err (by trivial) tail with done | ⟨_, tail⟩
      · exact done
      rcases bss_bind_error tail with hset | ⟨_, c2, setRan, tail⟩
      · unfold setKernel at hset; simp only [StateT.run_modify] at hset; cases hset
      have hc2 : c2 = {ctx with kernel := resumeKernel ctx.kernel task entry} := by cases setRan; rfl
      subst hc2
      rcases bss_bind_error tail with hbody | ⟨outcome, c3, _, tail⟩
      · have hbody' : (Vsock.resumeTransfer it false false).run
            {ctx with kernel := resumeKernel ctx.kernel task entry} = .error _ := hbody
        exact vsock_receive_bss_no_grewStack conn ready true hBuf hCap hBss (hRes.symm.trans hbody')
      · exact ng_run (by repeat' ng_step) tail
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    simp only [hstep, ok_bind] at err
    split at err
    · cases hr : (Driver.releaseUnheld task.space).run mid with
      | error est =>
        simp only [StateT.run_bind, hr] at err; cases err
        exact releaseUnheld_no_grewStack task.space mid _ hr
      | ok pair2 =>
        simp only [StateT.run_bind, hr, ok_bind, StateT.run_pure] at err; cases err
    · cases err

private theorem bss_rel_of_rseqRefresh {buf count : Nat} {k : KernelData} {t : Task}
    (hFind : k.task? pid1 = some t) :
    ReadBssRel buf count k (Rseq.scheduleRefreshFor k pid1) := by
  have hMod : (Rseq.scheduleRefreshFor k pid1).task? pid1 = some (Rseq.scheduleRefresh t) := by
    unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
    rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
    simp only [show compare pid1 pid1 = Ordering.eq from rfl, ↓reduceIte, ← Std.TreeMap.get?_eq_getElem?]
    have hFind' : k.tasks.get? pid1 = some t := hFind
    rw [hFind']; rfl
  have hSp : (Rseq.scheduleRefresh t).space = t.space := by unfold Rseq.scheduleRefresh; cases t.rseq <;> rfl
  have hFt : (Rseq.scheduleRefresh t).fileTable = t.fileTable := by unfold Rseq.scheduleRefresh; cases t.rseq <;> rfl
  refine ⟨fun t0 ht0 => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun a _ _ => ?_, fun _ _ _ _ => rfl⟩
  · obtain rfl := Option.some.inj (hFind.symm.trans ht0)
    exact ⟨Rseq.scheduleRefresh t, hMod, hSp, hFt⟩
  · unfold gateByteData
    have hSpEq : (Rseq.scheduleRefreshFor k pid1).spaces = k.spaces := rfl
    simp only [hMod, hFind, KernelData.space?, hSpEq, bind, Option.bind, hSp]; rfl

private theorem krel_of_current {buf count : Nat} {k : KernelData} (cur : Option Tid) :
    KRel buf count k {k with current := cur} := KRel.of_current buf count k cur

private theorem krel_of_rseqRefresh {buf count : Nat} {k : KernelData} {t : Task}
    (hFind : k.task? pid1 = some t) : KRel buf count k (Rseq.scheduleRefreshFor k pid1) :=
  ⟨bss_rel_of_rseqRefresh hFind, rfl, fun _ h => Std.TreeMap.mem_modify.mp h, fun _ _ _ _ => rfl,
   fun _ sock _ q h1 h2 => ⟨sock, q, h1, h2⟩⟩

/-- A read whose kernel effect satisfies `ReadTaskEffect P` and leaves PID 1 blocked on `wait`
saved a `wait` with `P wait`. -/
private theorem blocked_wait_of_effect {P : Wait → Prop} {k a : KernelData} {o : Outcome} {task : Task}
    {en en0 : SyscallEntry} {wait : Wait}
    (eff : ReadTaskEffect P k a o) (cur : k.current = some pid1) (found : k.task? pid1 = some task)
    (phase : task.phase = .syscall en0)
    (hb : a.task? pid1 = some {task with phase := .blocked en wait}) : P wait := by
  cases eff with
  | returned tasksA =>
    have h1 : a.task? pid1 = some task := by
      change a.tasks.get? pid1 = _; rw [tasksA]; exact found
    have h2 := congrArg Task.phase (Option.some.inj (h1.symm.trans hb))
    rw [phase] at h2; cases h2
  | @blocked tid' t' en' w' selected' found' _ wait' tasksA =>
    obtain rfl : tid' = pid1 := Option.some.inj (selected'.symm.trans cur)
    obtain rfl : task = t' := Option.some.inj (found.symm.trans found')
    have h1 : a.task? pid1 = some {task with phase := .blocked en' w'} := by
      simpa only [KernelData.task?, tasksA, ↓reduceIte] using
        task?_setTask k pid1 pid1 {task with phase := .blocked en' w'}
    have h2 := congrArg Task.phase (Option.some.inj (h1.symm.trans hb))
    obtain ⟨-, rfl⟩ := Task.Phase.blocked.inj h2
    exact wait'

/-- On an initial PID-1 `SYS_read` `.reply` at `siteAt h s = .readFrame` targeting a BSS range
`[buf, buf + count) ⊆ Pid1BssAddress`, preserves `KRel`, `ProcessDomain`, `es = []`,
`ModelFileReady` (if disjoint from `0x5510dc..0x5510e0`), and returns either to selected user mode
at `entry.returnPoint.rip` with `rax = v` and all other regs = `entry.context`, or to `.blocked` with
`current = none`. -/
theorem read_reply_bss_rel {h s w answers u es c} {task : Task} {entry : SyscallEntry}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame)
    (curS : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phaseS : task.phase = .syscall entry)
    {child : Option Tid} (noChild : ProcessDomain s.external child)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 0)
    (hBss : ∀ i < c.args.arg3.toNat, Pid1BssAddress (c.args.arg2.toNat + i)) :
    KRel c.args.arg2.toNat c.args.arg3.toNat s.external u.external ∧
    ProcessDomain u.external child ∧ es = [] ∧
    (∀ off, (∀ i < c.args.arg3.toNat, ∀ j < 4, c.args.arg2.toNat + i ≠ 0x5510dc + j) →
      ModelFileReady s off → ModelFileReady u off) ∧
    ((∃ v : BitVec 64, Control.selected u ∧ u.RIP = entry.returnPoint.rip ∧
        u.regValue .rax = v ∧ (∀ r : X86.Syntax.Reg, r ≠ .rax → u.regValue r = entry.context.get r) ∧
        c.result = some v.toInt ∧ v.toInt.toNat ≤ c.args.arg3.toNat) ∨
     (∃ t wait, u.external.task? pid1 = some t ∧ t.phase = .blocked entry wait ∧
        u.external.current = none ∧ c.result = none ∧ c.args = Engine.syscallArguments entry.context ∧
        CheckedReadWait (Read.Arguments.decode c.args) wait ∧
        ∃ table desc, s.external.currentFileTable? = some table ∧
          table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some desc ∧
          wait.references.head? = some desc.openFileId)) := by
  rcases c with ⟨ctid, cnr, cargs, cres⟩
  dsimp only at pid nr hBss ⊢
  subst pid
  subst nr
  have hist := nonempty_at_wire_site inv (by rw [site]; decide)
  obtain ⟨_, _, _, _, _, _, _, _, _, fd, _⟩ := (inv.endpoint.refined.wire hist).reading _ _ _ _ site call rfl rfl
  obtain ⟨table, desc, opened, sock, peer, q, tableAt, descAt, _, fileAt, _, target, sfound, connected, _⟩ :=
    initial_session_socket fd rfl curS
  have connFd : ConnectedReadFd s.external (cargs.arg1.setWidth 32).toNat :=
    ⟨table, desc, opened, _, sock, peer, q, tableAt, descAt, fileAt, target, sfound, connected⟩
  obtain ⟨r, dispatch, finish, silent, bound, effect, back⟩ :=
    read_site_dispatch_checked inv site step call rfl rfl
  have route : catalog.lookup 0 = some (fun a => growingStacks (Read.execute (Read.Arguments.decode a))) := rfl
  obtain ⟨last, body, evEq, tasksEq, driverEq⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  have rdyS : BssSpaceReady s.external := BssSpaceReady.of_inv inv curS
  obtain ⟨after, execOk, lastEq⟩ := growingStacks_no_grew (fun stop err =>
    read_execute_bss_no_grewStack connFd rdyS hBss err) body
  obtain ⟨hRel0, hWaitE⟩ := read_execute_bssRel connFd rdyS hBss execOk
  have hNoKvmAfter : VM.NoKvm after.kernel :=
    Contracts.Attempt.noKvm_of_tables inv.endpoint.noKvm hRel0.bss.openFiles hRel0.bss.kvm
  have hRkEq : r.kernel = after.kernel := by
    have hLastK : last.kernel = after.kernel := by rw [lastEq]
    rw [driverEq (hLastK ▸ hNoKvmAfter), hLastK]
  have hRelR : KRel cargs.arg2.toNat cargs.arg3.toNat s.external r.kernel :=
    hRkEq ▸ hRel0
  have hProcR : r.kernel.processes = s.external.processes := hRelR.bss.processes
  obtain ⟨ref, hPendRef, hNrRef, argsEq, observe⟩ := Contracts.Attempt.call_reply rfl call
  obtain ⟨origTask, origPhase, _⟩ := Contracts.Attempt.ref_task ref
  have sameT : ref.task = task := Option.some.inj (origTask.symm.trans found)
  have sameEn : ref.entry = entry := Task.Phase.syscall.inj (origPhase.symm.trans ((congrArg Task.phase sameT).trans phaseS))
  have hfPid1 : s.external.tasks.get? pid1 = some task := found
  have hMemPid1 : pid1 ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.TreeMap.get?_eq_getElem?, hfPid1]; rfl)
  cases how : r.outcome with
  | returns v =>
    rw [how] at effect bound
    obtain ⟨tasksR⟩ := effect
    obtain ⟨_, vEq, within⟩ := bound.resolve_left (by intro h; cases h)
    cases vEq
    have quietR : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseqNotify = false := by
      intro t ht
      have hOld : s.external.task? pid1 = some t := by simpa only [KernelData.task?, tasksR] using ht
      exact ⟨inv.endpoint.pid1Quiet.not_pending hOld, (pid1_rseq_none mi hOld).2⟩
    have hNrZero : Engine.syscallNumber ref.entry.context = 0 :=
      BitVec.eq_of_toNat_eq (by rw [← hNrRef]; rfl)
    have hDispPid : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
        (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
      rw [hNrZero, ← argsEq]; exact dispatch
    obtain ⟨cR, uEq, esEq⟩ := returning_reply_state hPendRef
      (inv.endpoint.pid1Process.seccomp ref) hDispPid how quietR step
    have hTaskR : r.kernel.task? pid1 = some task := by simpa only [KernelData.task?, tasksR] using found
    have hCrTask : cR.task = task := Option.some.inj ((Option.get_mem cR.present).symm.trans hTaskR)
    have hCrEntry : cR.entry = entry :=
      Task.Phase.syscall.inj ((Cleanup.phase_of_pending cR).symm.trans (hCrTask ▸ phaseS))
    have atRet : u = VM.returned s entry v u.external := by
      rw [uEq]; change VM.returned s cR.entry v _ = _; rw [hCrEntry]; rfl
    have hExtU : u.external = r.kernel.setTask pid1 {cR.task with phase := .user} := by
      rw [uEq]; rfl
    have hRelU : KRel cargs.arg2.toNat cargs.arg3.toNat s.external u.external :=
      hRelR.trans (hExtU ▸ KRel.of_setTask_pid1 _ _ _ cR.task {cR.task with phase := .user}
        (Option.get_mem cR.present) rfl rfl)
    have hDomU : ProcessDomain u.external child :=
      noChild.of_domains (fun tid ht => by
        rw [hExtU, KernelData.setTask] at ht
        by_cases h1 : tid = pid1
        · subst h1; exact hMemPid1
        · simpa [Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1, tasksR] using ht)
        (fun p hp => by rw [hExtU, KernelData.setTask] at hp; simpa [hProcR] using hp)
    have hVal : cres = some v.toInt :=
      (Cleanup.completed_reply_observation call how (fun t ht => (quietR t ht).1) finish).1
    have hSelU : Control.selected u := by
      refine ⟨by rw [hExtU]; exact cR.selected, ?_⟩
      rw [hExtU]; simp [task?_setTask, Task.Phase.isUser]
    have hRipU : u.RIP = entry.returnPoint.rip := by
      rw [atRet]; change (entry.complete v).RIP = entry.returnPoint.rip; simp [SyscallEntry.complete]
    have hRaxU : u.regValue .rax = v := by
      rw [atRet]; change (entry.context.set .rax v).get .rax = v
      simp [Machine.ThreadContext.set, Machine.ThreadContext.get]
    have hRegU : ∀ r0 : X86.Syntax.Reg, r0 ≠ .rax → u.regValue r0 = entry.context.get r0 := by
      intro r0 hne; rw [atRet]; change (entry.context.set .rax v).get r0 = entry.context.get r0
      cases r0 <;> first | exact (hne rfl).elim |
        (simp only [Machine.ThreadContext.set, Machine.ThreadContext.get, Syntax.Reg.fin];
         exact Vector.getElem_set_ne _ _ (by decide))
    refine ⟨hRelU, hDomU, esEq.trans silent, fun off disj r0 => hRelU.modelFileReady disj r0,
      .inl ⟨v, hSelU, hRipU, hRaxU, hRegU, hVal, within⟩⟩
  | blocked =>
    rw [how] at effect
    cases effect with
    | @blocked tid t0 en wait selected hFound0 hPhase0 allowed tasksEqR =>
      obtain rfl : tid = pid1 := Option.some.inj (selected.symm.trans curS)
      obtain rfl : task = t0 := Option.some.inj (found.symm.trans hFound0)
      obtain rfl : entry = en := Task.Phase.syscall.inj (phaseS.symm.trans hPhase0)
      have hPresent : r.kernel.task? pid1 = some {task with phase := .blocked entry wait} := by
        simpa only [KernelData.task?, tasksEqR, ↓reduceIte] using
          task?_setTask s.external pid1 pid1 {task with phase := .blocked entry wait}
      have hPresent' : r.kernel.tasks.get? pid1 = some {task with phase := .blocked entry wait} := hPresent
      have hExtU : ∃ k', u.external = {k' with current := none} ∧ es = r.events ∧
          (k' = r.kernel ∨ k' = Rseq.scheduleRefreshFor r.kernel pid1) := by
        simp only [Engine.completeSyscall, Rseq.guardTransition, how] at finish
        split at finish <;> try contradiction
        split at finish
        · cases finish; exact ⟨r.kernel, rfl, rfl, .inl rfl⟩
        · rw [hPresent] at finish; dsimp only at finish
          split at finish <;> try contradiction
          cases finish; exact ⟨Rseq.scheduleRefreshFor r.kernel pid1, rfl, rfl, .inr rfl⟩
      obtain ⟨k', hKu, hEsU, hKCase⟩ := hExtU
      have hRelK : KRel cargs.arg2.toNat cargs.arg3.toNat s.external k' := by
        rcases hKCase with rfl | rfl
        · exact hRelR
        · exact hRelR.trans (krel_of_rseqRefresh hPresent)
      have hRelU : KRel cargs.arg2.toNat cargs.arg3.toNat s.external u.external :=
        hRelK.trans (hKu ▸ krel_of_current none)
      have hDomU : ProcessDomain u.external child := by
        rcases hKCase with rfl | rfl
        · exact noChild.of_domains (fun tid ht => by
            rw [hKu] at ht; change tid ∈ r.kernel.tasks at ht
            by_cases h1 : tid = pid1
            · subst h1; exact hMemPid1
            · simpa [KernelData.setTask, Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1, tasksEqR] using ht)
            (fun p hp => by rw [hKu] at hp; simpa [hProcR] using hp)
        · exact noChild.of_domains (fun tid ht => by
            rw [hKu] at ht
            change tid ∈ r.kernel.tasks.modify pid1 Rseq.scheduleRefresh at ht
            rw [Std.TreeMap.mem_modify] at ht
            by_cases h1 : tid = pid1
            · subst h1; exact hMemPid1
            · simpa [KernelData.setTask, Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1, tasksEqR] using ht)
            (fun p hp => by
              rw [hKu] at hp; change p ∈ r.kernel.processes at hp; rwa [hProcR] at hp)
      have hVal : cres = none := by
        have hv := Contracts.Attempt.complete_blocked how (fun t got => by
          cases Option.some.inj (got.symm.trans hPresent); exact ⟨_, _, rfl⟩) finish
        exact observe.trans (show (Contracts.Attempt.callValue u pid1).map BitVec.toInt = none by rw [hv]; rfl)
      have hBlockedU : ∃ t, u.external.task? pid1 = some t ∧ t.phase = .blocked entry wait := by
        rcases hKCase with rfl | rfl
        · exact ⟨{task with phase := .blocked entry wait}, by rw [hKu]; exact hPresent, rfl⟩
        · refine ⟨Rseq.scheduleRefresh {task with phase := .blocked entry wait}, ?_, rfl⟩
          rw [hKu]
          unfold Rseq.scheduleRefreshFor KernelData.modifyTask KernelData.task?
          change (r.kernel.tasks.modify pid1 Rseq.scheduleRefresh).get? pid1 = _
          rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
          simp only [show compare pid1 pid1 = Ordering.eq from rfl, ↓reduceIte, ← Std.TreeMap.get?_eq_getElem?, hPresent']
          rfl
      have hWaitFile : ∃ table desc, s.external.currentFileTable? = some table ∧
          table.descriptors.get? (cargs.arg1.setWidth 32).toNat = some desc ∧
          wait.references.head? = some desc.openFileId := by
        obtain ⟨it, hw, table, desc, ht, hd, hf⟩ :=
          blocked_wait_of_effect hWaitE curS found phaseS (hRkEq ▸ hPresent)
        exact ⟨table, desc, ht, hd, by rw [hw]; simp [Wait.references, SocketWait.references, hf]⟩
      obtain ⟨tU, hTaskU, hPhU⟩ := hBlockedU
      refine ⟨hRelU, hDomU, hEsU.trans silent, fun off disj r0 => hRelU.modelFileReady disj r0,
        .inr ⟨tU, wait, hTaskU, hPhU, by rw [hKu], hVal, sameEn ▸ argsEq, allowed, hWaitFile⟩⟩
  | _ => rw [how] at effect; cases effect

/-- A retry on a connected VSOCK socket preserves the BSS read frame when a descriptor
retains the iterator's open file. Both boot and session reads use this path. -/
theorem read_resume_bss_rel_of_connected {h s w answers u es} {task : Task} {entry : SyscallEntry}
    {it : SocketTransfer} {args : Read.Arguments} {file flags}
    (inv : Invariant installed h s w)
    (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : s.external.current ≠ some pid1)
    {child : Option Tid} (noChild : ProcessDomain s.external child)
    {id sock peer q} (conn : Connected ⟨resumeKernel s.external task entry,answers,[],some [],Engine.cpuInfo P⟩
      it id sock peer q) (retained : DescriptorRetains s.external it.file)
    (shape : it = Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (hBufAddr : Pid1BssAddress args.buffer.toNat)
    (hBss : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KRel args.buffer.toNat args.count.toNat s.external u.external ∧
    ProcessDomain u.external child ∧ es = [] ∧ u.external.current = s.external.current ∧
    (∀ off, (∀ i < args.count.toNat, ∀ j < 4, args.buffer.toNat + i ≠ 0x5510dc + j) →
      ModelFileReady s off → ModelFileReady u off) ∧
    ((∃ t', u.external.task? pid1 = some t' ∧ t'.phase = .blocked entry (.socket (.vsock (.receive it)))) ∨
     (∃ (t' : Task) (v : BitVec 64), u.external.task? pid1 = some t' ∧ t'.phase = .parked (entry.complete v))) := by
  have hRan : ∃ r, Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r ∧
      u = {s with external := r.kernel} ∧ es = r.events := by
    have next_of_guard : ∀ {g : Bool} {res : Step.Result}, (if g then .reject else res) = .next u es → res = .next u es :=
      fun {g _} h => by cases g <;> simp_all
    cases hr : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) with
    | error stop =>
      simp only [Engine.step] at step
      have hres := next_of_guard (next_of_guard (next_of_guard step))
      rw [hr] at hres; cases stop <;> cases hres
    | ok r =>
      obtain ⟨hu, hes⟩ := accepted_resume_state hr step
      exact ⟨r, rfl, hu, hes⟩
  obtain ⟨r, ran, hu, hes⟩ := hRan
  have quiet : task.signalPending = false := inv.endpoint.pid1Quiet.not_pending found
  have hTsp : task.space = ⟨0⟩ := inv.endpoint.refined.machine.images.taskSpace task found
  have rdyRes : BssSpaceReady (resumeKernel s.external task entry) :=
    BssSpaceReady.of_resumeKernel inv rfl rfl hTsp
  have hBuf : it.buffers = [⟨args.buffer.toNat + it.completed, it.remaining⟩] := by
    simp [shape, Stream.scalar]
  have hCap : it.completed + it.remaining ≤ args.count.toNat := by
    simp [shape, Stream.scalar]; exact Nat.min_le_left ..
  obtain ⟨v0, last, packet, rKEq⟩ := Contracts.Attempt.syscalls_run_ok ran
  obtain ⟨after, withDrv, lastEq⟩ := growingStacks_no_grew (fun stop err =>
    resumeStep_bss_no_grewStack found blocked away quiet retained
      ⟨conn.file, conn.socket, conn.connection⟩ rdyRes hBuf hCap hBss err) packet
  -- Now unpack `withDriverReleaseOnCompletion` and `resumeStep`:
  unfold withDriverReleaseOnCompletion at withDrv
  simp only [StateT.run_bind, StateT.run_get, pure_bind, found] at withDrv
  let ctx0 : Context := ⟨s.external, answers, [], some [], Engine.cpuInfo P⟩
  cases hstep : (resumeStep pid1).run ctx0 with
  | error st => change (resumeStep pid1).run ctx0 = _ at hstep; rw [hstep] at withDrv; cases withDrv
  | ok pair =>
    obtain ⟨zv, mid⟩ := pair
    obtain ⟨normal, out, raw, hTransfer⟩ := resume_step_receive found blocked away quiet hstep
    have hct : (resumeKernel s.external task entry).currentTask? = some {task with phase := .syscall entry} := by
      simp [KernelData.currentTask?, resumeKernel, task?_setTask]
    have quiet' : ({task with phase := .syscall entry} : LinuxUser.Task).signalPending = false := quiet
    have hRecv : (Vsock.receive it true).run
        {kernel := resumeKernel s.external task entry, answers := answers, events := [],
         failedGrowths := some [], cpu := Engine.cpuInfo P} = .ok (out, raw) := by
      unfold Vsock.resumeTransfer at hTransfer
      simpa [ctx0, StateT.run_bind, getCurrentTask, StateT.run_get, StateT.run_pure, pure_bind, hct, quiet'] using hTransfer
    have hRelRecv : KRel args.buffer.toNat args.count.toNat (resumeKernel s.external task entry) raw.kernel :=
      vsock_receive_bssRel ⟨conn.file, conn.socket, conn.connection⟩ rdyRes true hBuf hCap hBss hRecv
    have hResInit : KRel args.buffer.toNat args.count.toNat s.external (resumeKernel s.external task entry) :=
      (krel_of_current (some pid1)).trans (KRel.of_setTask_pid1 _ _ _ task {task with phase := .syscall entry} found rfl rfl)
    have hRelRaw : KRel args.buffer.toNat args.count.toNat s.external raw.kernel :=
      hResInit.trans hRelRecv
    have hRange : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit := by
      by_cases h0 : args.count.toNat = 0
      · rw [h0]; unfold Pid1BssAddress at hBufAddr; change args.buffer.toNat + 0 ≤ 2^47 - 4096; omega
      · have hEnd := hBss (args.count.toNat - 1) (by omega)
        unfold Pid1BssAddress at hEnd
        change args.buffer.toNat + args.count.toNat ≤ 2^47 - 4096; omega
    obtain ⟨hResEv, hResOut⟩ := read_resume_dispatch found blocked away quiet shape hRange retained inv.endpoint.noKvm
      ⟨conn.file, conn.socket, conn.connection⟩ ran
    -- Check `mid.kernel` from `resume_step_read_return` or `resume_step_read_block`:
    obtain ⟨hEvMid, hNoKvmMid, _⟩ := read_resume_step found blocked away quiet shape hRange retained inv.endpoint.noKvm
      ⟨conn.file, conn.socket, conn.connection⟩ hstep
    have hSkip : (Driver.releaseUnheld task.space).run mid = .ok ((), mid) :=
      VM.releaseUnheld_run_of_allKvmReferenced _ _ hNoKvmMid.allKvmReferenced
    have hAfterEq : after = mid := by
      rw [hstep, ok_bind] at withDrv
      split at withDrv
      · simp only [StateT.run_bind, hSkip, ok_bind, StateT.run_pure] at withDrv; cases withDrv; rfl
      · cases withDrv; rfl
    have hExtU : u.external = mid.kernel := by
      rw [hu]; dsimp only; rw [rKEq, lastEq, hAfterEq]
    obtain ⟨_, frame⟩ := resume_receive_kernel_checked ⟨conn.file, conn.socket, conn.connection⟩ false hTransfer
    let issuing : LinuxUser.Task := {task with phase := .syscall entry}
    have issued : (resumeKernel s.external task entry).task? pid1 = some issuing := by
      simp [resumeKernel, issuing, task?_setTask]
    have hRelAndOut : KRel args.buffer.toNat args.count.toNat s.external mid.kernel ∧
        ProcessDomain mid.kernel child ∧ mid.kernel.current = s.external.current ∧
        ((∃ t', mid.kernel.task? pid1 = some t' ∧ t'.phase = .blocked entry (.socket (.vsock (.receive it)))) ∨
         (∃ (t' : Task) (v : BitVec 64), mid.kernel.task? pid1 = some t' ∧ t'.phase = .parked (entry.complete v))) := by
      cases frame with
      | @returned v tables =>
        let parked : LinuxUser.Task := {task with
          phase := .parked (entry.complete v),
          restartBlock := if v = Errno.ERESTART_RESTARTBLOCK.result then
            some (Wait.socket (.vsock (.receive it))).restartBlock else task.restartBlock}
        let final : KernelData := {raw.kernel.setTask pid1 parked with current := s.external.current}
        have running : raw.kernel.current = some pid1 := tables.current
        have active : raw.kernel.task? pid1 = some issuing := by
          have lookup : raw.kernel.task? pid1 = (resumeKernel s.external task entry).task? pid1 := by
            simp only [KernelData.task?, tables.tasks]
          rw [lookup]; exact issued
        have current : raw.kernel.currentTask? = some issuing := by
          simp [KernelData.currentTask?, running, active]
        have held := (retained.of_tables (u := final) tables.descriptors).held
        have order : (Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld = [] := by
          simp [Wait.releaseOrder, Wait.references, SocketWait.references, held]
        have hMidEq : mid = {raw with kernel := final} := by
          have hOps : waitOperations pid1 task entry (.socket (.vsock (.receive it))) =
              ⟨.asCurrent (Vsock.resumeTransfer it false false), some (Vsock.resumeTransfer it false true), true⟩ := rfl
          have kEq : ({s.external with current := some pid1}.setTask pid1 {task with phase := .syscall entry}) =
              resumeKernel s.external task entry := rfl
          change Vsock.resumeTransfer it false false ⟨resumeKernel s.external task entry, answers, [], some [], Engine.cpuInfo P⟩ = _ at hTransfer
          cases code : Errno.restartCode? v with
          | some code =>
            simp [ctx0, resumeStep, found, blocked, away, normal, hOps, readIfNext, peekAnswer?, discard,
              Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply, setKernel,
              getCurrentTask, current, issuing, quiet, code, get, getThe, MonadStateOf.get, StateT.get,
              pure, StateT.pure, bind, StateT.bind, Except.bind, Except.pure, modify, modifyGet,
              MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, kEq, hTransfer] at hstep
            all_goals cases hstep
          | none =>
            -- lean-x86: the copy of `Contracts.Wire.resume_step_read_return`'s run.
            have result : (resumeStep pid1).run ctx0 = .ok (0, {raw with kernel := final}) := by
              simp [ctx0, resumeStep, found, blocked, away, normal, hOps, readIfNext, peekAnswer?, discard,
                Functor.mapConst, StateT.map, Function.comp_apply, Function.const_apply, setKernel,
                getCurrentTask, current, issuing, running, code, getCurrent, modifyCurrentTask, modifyKernel,
                pure, StateT.pure, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, modify,
                modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run, Except.bind, Except.pure,
                kEq, hTransfer]
              all_goals (try simp only [final, parked, issuing] at order
                         simp [order, setReleased_eq, KernelData.releaseOutputs_of_sockets, modify, modifyGet,
                           MonadStateOf.modifyGet, StateT.modifyGet, parked, final, issuing, pure, Except.pure,
                           StateT.pure, bind, StateT.bind, Except.bind, StateT.run, List.foldlM_nil])
            exact congrArg Prod.snd (Except.ok.inj (hstep.symm.trans result))
        have hRelMid : KRel args.buffer.toNat args.count.toNat s.external mid.kernel := by
          rw [hMidEq]
          exact (hRelRaw.trans (KRel.of_setTask_pid1 _ _ _ issuing parked active rfl rfl)).trans
            (krel_of_current s.external.current)
        have hfPid1 : s.external.tasks.get? pid1 = some task := found
        have hMemPid1 : pid1 ∈ s.external.tasks :=
          Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.TreeMap.get?_eq_getElem?, hfPid1]; rfl)
        have hDomMid : ProcessDomain mid.kernel child := by
          rw [hMidEq]
          exact noChild.of_domains (fun tid ht => by
            change tid ∈ (raw.kernel.setTask pid1 parked).tasks at ht
            by_cases h1 : tid = pid1
            · subst h1; exact hMemPid1
            · have : tid ∈ (resumeKernel s.external task entry).tasks := by
                simpa [KernelData.setTask, Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1, tables.tasks] using ht
              simpa [resumeKernel, KernelData.setTask, Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1] using this)
            (fun p hp => by
              simpa [final, KernelData.setTask, hRelRaw.bss.processes] using hp)
        refine ⟨hRelMid, hDomMid, by rw [hMidEq], .inr ⟨parked, v, ?_, rfl⟩⟩
        rw [hMidEq]; change (raw.kernel.setTask pid1 parked).task? pid1 = some parked
        simpa only [↓reduceIte] using task?_setTask raw.kernel pid1 pid1 parked
      | @blocked tid t en selected present phase written =>
        have tidEq : tid = pid1 := Option.some.inj selected.symm
        subst tid
        cases Option.some.inj (present.symm.trans issued)
        cases Task.Phase.syscall.inj phase
        let suspended : LinuxUser.Task := {issuing with phase := .blocked entry (.socket (.vsock (.receive it)))}
        have lookup : raw.kernel.task? pid1 = some suspended := by rw [written]; simp [task?_setTask, suspended]
        have same := resume_step_read_block found blocked away normal quiet hTransfer (written ▸ rfl) lookup
          (show suspended.phase = _ from rfl) hstep
        have hRelMid : KRel args.buffer.toNat args.count.toNat s.external mid.kernel := by
          rw [same]
          exact hRelRaw.trans (krel_of_current s.external.current)
        have hfPid1 : s.external.tasks.get? pid1 = some task := found
        have hMemPid1 : pid1 ∈ s.external.tasks :=
          Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [← Std.TreeMap.get?_eq_getElem?, hfPid1]; rfl)
        have hDomMid : ProcessDomain mid.kernel child := by
          rw [same]
          exact noChild.of_domains (fun tid ht => by
            change tid ∈ raw.kernel.tasks at ht
            rw [written] at ht
            by_cases h1 : tid = pid1
            · subst h1; exact hMemPid1
            · simpa [resumeKernel, KernelData.setTask, Std.TreeMap.mem_insert, beq_iff_eq, Ne.symm h1] using ht)
            (fun p hp => by
              change p ∈ raw.kernel.processes at hp
              rw [written] at hp
              simpa [resumeKernel, KernelData.setTask] using hp)
        exact ⟨hRelMid, hDomMid, by rw [same], .inl ⟨suspended, by rw [same]; exact lookup, rfl⟩⟩
    exact ⟨hExtU ▸ hRelAndOut.1, hExtU ▸ hRelAndOut.2.1, hes.trans hResEv, hExtU ▸ hRelAndOut.2.2.1,
      fun off disj r0 => (hExtU ▸ hRelAndOut.1).modelFileReady disj r0, hExtU ▸ hRelAndOut.2.2.2⟩

/-- On a PID-1 `SYS_read` `.resume` at `siteAt h s = .readFrame` targeting a BSS range
`[args.buffer, args.buffer + args.count) ⊆ Pid1BssAddress`, preserves `KRel`, `ProcessDomain`,
`es = []`, `ModelFileReady` (if disjoint from `0x5510dc..0x5510e0`), and either remains `.blocked`
or parks `entry.complete v`. -/
theorem read_resume_bss_rel {h s w answers u es} {task : Task} {entry : SyscallEntry}
    {it : SocketTransfer} {args : Read.Arguments} {file flags}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame)
    (found : s.external.task? pid1 = some task)
    (blocked : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : s.external.current ≠ some pid1)
    (nrEntry : Engine.syscallNumber entry.context = 0)
    {child : Option Tid} (noChild : ProcessDomain s.external child)
    (argsEq : args = Read.Arguments.decode (Engine.syscallArguments entry.context))
    (shape : it = Stream.scalar file flags args.buffer (min args.count.toNat maxRwCount))
    (hBufAddr : Pid1BssAddress args.buffer.toNat)
    (hBss : ∀ i < args.count.toNat, Pid1BssAddress (args.buffer.toNat + i))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    KRel args.buffer.toNat args.count.toNat s.external u.external ∧
    ProcessDomain u.external child ∧ es = [] ∧ u.external.current = s.external.current ∧
    (∀ off, (∀ i < args.count.toNat, ∀ j < 4, args.buffer.toNat + i ≠ 0x5510dc + j) →
      ModelFileReady s off → ModelFileReady u off) ∧
    ((∃ t', u.external.task? pid1 = some t' ∧ t'.phase = .blocked entry (.socket (.vsock (.receive it)))) ∨
     (∃ (t' : Task) (v : BitVec 64), u.external.task? pid1 = some t' ∧ t'.phase = .parked (entry.complete v))) := by
  have hCallRes : ∃ c, (Edge.mk s (.resume pid1 answers) u es).call = some c ∧ c.tid = pid1 := by
    cases hc : (Edge.mk s (.resume pid1 answers) u es).call with
    | none =>
      unfold Edge.call at hc
      simp only [Option.bind_eq_bind, found, Option.bind_some, blocked] at hc
      simp at hc
    | some c =>
      exact ⟨c, rfl, (Contracts.Attempt.call_resume rfl hc).1⟩
  obtain ⟨c, hCall, hPid⟩ := hCallRes
  have hNrC : c.nr = 0 := by
    obtain ⟨_, tk, en, w0, hF, hB, hNr, _, _⟩ := Contracts.Attempt.call_resume rfl hCall
    obtain rfl := Option.some.inj (hF.symm.trans found)
    obtain ⟨rfl, _⟩ := Task.Phase.blocked.inj (hB.symm.trans blocked)
    rw [hNr, nrEntry]; rfl
  obtain ⟨id, sock, peer, q, conn, _, _⟩ :=
    read_resume_socket inv site hCall hPid hNrC found blocked answers (some []) (Engine.cpuInfo P)
  have retained : DescriptorRetains s.external it.file := by
    simpa only [Pid1DescriptorRetains, DescriptorRetains] using mi.fds.blockedSession found (.inl blocked)
  exact read_resume_bss_rel_of_connected inv found blocked away noChild conn retained shape hBufAddr hBss step

end ProvableZdr.Gate.Proof.ReadParts
