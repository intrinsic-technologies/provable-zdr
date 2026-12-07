import Lean
import ProvableZdr.Gate.Contracts.Launch.ParentSilent
import ProvableZdr.Gate.Contracts.Launch.Setup
import ProvableZdr.Gate.Contracts.Launch.ClockLoads
import ProvableZdr.Gate.Contracts.BootEntry
import ProvableZdr.Gate.Contracts.CallSetup.RetGuard
import ProvableZdr.Gate.Proof.Successor
import ProvableZdr.Gate.Proof.Files.PrivateCopy
import ProvableZdr.Gate.Contracts.Sink.Sleep
import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import LinuxUserProofs.VM.Reply
import LinuxUserProofs.VM.KvmRelease
import LinuxUserProofs.VM.UserMemory

/-! # Emitting step at the `.deadlines` site

`enterSite` hands control to `.deadlines` at `ReleasePC.clock = 0x4036db` (`call 0x400310`, the
`clock_gettime(CLOCK_MONOTONIC, rsp + 0x1e0)` wrapper). Because `clock_gettime` (nr 228) updates
the monitor (`requestStep` case 228 in `Spec/Gate/Observation.lean`), `.deadlines` is NOT all-quiet:
`DeadlineNoEmission` in `DeadlineSiteCase.lean` is false at the `clock_gettime` reply.

This module proves:
* `reached_deadlines_site`: every `.deadlines`-owned state either is at `0x4036db` or has an
  archived entry at `0x4036db` with no intervening `enterSite`.
* `deadlines_emitting_reply_or_resume`: every emitting step at `.deadlines` is a PID-1 `.reply` or
  `.resume` (all `.run`, `.schedule`, `.trigger`, `.reapExternal` steps are silent or rejected).
* `clock_reply_post`: for the `clock_gettime` (228) `.reply` arriving with `DeadlinesClockCut`,
  the full successor `Effect`, `SitePolicy .deadlines`, and NSM silence hold (`GatePost .deadlines`).
* `siteDeadlines_of_arrival`: assembles `SiteEmission MachineInv .deadlines` from
  `DeadlinesEmittingArrival`. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open X86 X86Proofs

open Lean in
local macro "sessionFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId)))

open Lean in
local macro "obsFn%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId)))

/-! ## Site origin and emitting turn classification -/

/-- `enterSite s = some .deadlines` iff PID 1 is selected in user mode at `ReleasePC.clock = 0x4036db`. -/
theorem deadlines_entry_of_mark {s : KernelState} (marked : enterSite s = some .deadlines) :
    Control.selected s ∧ s.RIP = 0x4036db := by
  unfold enterSite at marked
  split at marked
  · contradiction
  · rename_i selected
    have active : Control.selected s := by simpa [Control.selected] using selected
    refine ⟨active, ?_⟩
    split at marked
    · contradiction
    · split at marked <;> try contradiction
      all_goals try split at marked
      all_goals first
        | solve | cases marked
        | exact BitVec.eq_of_toNat_eq (by assumption)

private theorem last_deadlines_marker_rev (h : List Edge)
    (selected : h.reverse.foldl (fun site e => (enterSite e.before).getD site) .boot = .deadlines) :
    ∃ pre e after, h.reverse = pre ++ e :: after ∧ enterSite e.before = some .deadlines ∧
      ∀ q ∈ after, enterSite q.before = none := by
  induction h with
  | nil => contradiction
  | cons e h ih =>
    rw [List.reverse_cons] at selected ⊢
    cases mark : enterSite e.before with
    | some site =>
      simp [List.foldl_append, mark] at selected
      exact ⟨h.reverse, e, [], rfl, selected ▸ mark, by simp⟩
    | none =>
      obtain ⟨pre, x, tail, hist, entry, rest⟩ := ih (by simpa [List.foldl_append, mark] using selected)
      refine ⟨pre, x, tail ++ [e], by simp [hist, List.append_assoc], entry, ?_⟩
      intro q mem
      rcases List.mem_append.mp mem with old | last
      · exact rest _ old
      · simpa only [List.mem_singleton.mp last] using mark

/-- Every `.deadlines`-owned state is at `0x4036db` or follows a last archived `0x4036db` entry
with no intervening site marker. -/
theorem reached_deadlines_site {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .deadlines) :
    (Control.selected s ∧ s.RIP = 0x4036db) ∨
    ∃ pre e after v, h = pre ++ e :: after ∧
      Invariant installed pre e.before v ∧ Control.selected e.before ∧ e.before.RIP = 0x4036db ∧
      (∀ q ∈ after, enterSite q.before = none) ∧ enterSite s = none := by
  cases mark : enterSite s with
  | some localSite =>
    have eq : localSite = .deadlines := by simpa [siteAt, mark] using site
    exact .inl (deadlines_entry_of_mark (eq ▸ mark))
  | none =>
    have origin := last_deadlines_marker_rev h.reverse (by simpa [siteAt, mark] using site)
    rw [List.reverse_reverse] at origin
    obtain ⟨pre, e, after, rfl, entry, rest⟩ := origin
    obtain ⟨v, src⟩ := inv.prefix pre.length e (by simp)
    obtain ⟨sel, rip⟩ := deadlines_entry_of_mark entry
    exact .inr ⟨pre, e, after, v, rfl, by simpa using src, sel, rip, rest, rfl⟩

theorem nonempty_at_deadlines {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .deadlines) :
    h ≠ [] := by
  intro empty
  cases hr : inv.reached with
  | boot ok loaded =>
    have pc := (GateContract.bootEntry ok loaded).1
    rcases reached_deadlines_site inv site with ⟨_, rip⟩ | ⟨pre, e, after, _, split, _⟩
    · rw [pc] at rip; contradiction
    · cases pre <;> cases split
  | snoc _ _ =>
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) empty

/-- Every emitting step at `.deadlines` is a PID-1 `.reply` or `.resume`. -/
theorem deadlines_emitting_reply_or_resume {h s w d u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (net : NetworkDecision d = false) (atSite : gateSite h s d = .deadlines)
    (step : Engine.step P s d = .next u es) (emitting : Emitting h s d) :
    siteAt h s = .deadlines ∧
    ((∃ answers, d = .reply answers ∧ s.external.current = some pid1 ∧
      ((∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1) ∨
        (s.external.pendingSyscall? pid1 = none ∧ ∃ t, s.external.task? pid1 = some t ∧
          (t.phase = .exec ∨ ∃ ctx addr, t.phase = .starting ctx addr)))) ∨
    (∃ answers c, d = .resume pid1 answers ∧ (Edge.mk s (.resume pid1 answers) u es).call = some c ∧
      c.tid = pid1)) :=
  ⟨gateSite_parent_of_ne_launch atSite (by decide),
   parent_emitting_reply_or_resume (by decide) inv mi net atSite step emitting⟩

/-! ## Session lifetime constancy -/

section LifetimeConstancy
set_option maxRecDepth 8192

local syntax "unfold_session " ident : tactic
local macro_rules
  | `(tactic| unfold_session $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Session (`ProvableZdr.Spec.Gate ++ n.getId))))

local syntax "unfold_obs " ident : tactic
local macro_rules
  | `(tactic| unfold_obs $n:ident) =>
    `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Spec.Gate.Observation (`ProvableZdr.Spec.Gate ++ n.getId))))

private abbrev Life (n : Nat) (a : Monitor) : Prop := a.session.lifetimeMs = n

private theorem seal_life (s : Session) (ks i r e o) :
    ((sessionFn% sealBeforeSleep) s ks i r e o).lifetimeMs = s.lifetimeMs := by
  unfold_session sealBeforeSleep; split <;> rfl

private theorem noChild_life (s : Session) (ks i r) :
    ((sessionFn% noChild) s ks i r).lifetimeMs = s.lifetimeMs := seal_life ..

private theorem dispatch_life (s : Session) (f : Frame) :
    ((sessionFn% dispatch) s f).lifetimeMs = s.lifetimeMs := by
  unfold_session dispatch
  repeat' first | rfl | split

private theorem drain_life (k : Nat) (s : Session) :
    ((sessionFn% drain) k s).lifetimeMs = s.lifetimeMs := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold_session drain
    dsimp only [Id.run, pure, bind]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact (ih _).trans (dispatch_life _ _)

private theorem advance_life (s : Session) (i : Input) :
    ((sessionFn% advance) s i).lifetimeMs = s.lifetimeMs := by
  unfold_session advance
  split
  all_goals first
    | rfl
    | exact seal_life ..
    | exact noChild_life ..
    | (split <;> first | rfl | exact noChild_life .. | (split <;> first | rfl | (split <;> rfl)))

private theorem session_lifetimeMs_step (s : Session) (input : Input) :
    (Spec.Gate.step s input).lifetimeMs = s.lifetimeMs :=
  (drain_life _ _).trans (advance_life s input)

private theorem modify_session_eq (a : Monitor) (f : Attempt → Attempt) :
    ((obsFn% modifyAttempt) a f).session = a.session := by
  unfold_obs modifyAttempt; split <;> rfl

private theorem feed_session_eq (a : Monitor) (input : Input) :
    ((obsFn% feed) a input).session = Spec.Gate.step a.session input := by
  unfold_obs feed
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | rw [modify_session_eq] | split

private theorem accept_session_eq (a : Monitor) (bs : ByteArray) :
    (acceptBytes a bs).session = a.session := by
  unfold acceptBytes
  dsimp only [Id.run, pure, bind]
  repeat' first | rfl | rw [modify_session_eq] | split

private theorem feed_life {n} (a : Monitor) (input : Input) (old : Life n a) :
    Life n ((obsFn% feed) a input) := by
  unfold Life; rw [feed_session_eq, session_lifetimeMs_step]; exact old

private theorem modify_life {n} (a : Monitor) (f : Attempt → Attempt) (old : Life n a) :
    Life n ((obsFn% modifyAttempt) a f) := by
  unfold Life; rw [modify_session_eq]; exact old

private theorem accept_life {n} (a : Monitor) (bs : ByteArray) (old : Life n a) :
    Life n (acceptBytes a bs) := by
  unfold Life; rw [accept_session_eq]; exact old

private theorem life_if {n} (c : Prop) [Decidable c] (x y : Monitor)
    (left : Life n x) (right : Life n y) : Life n (if c then x else y) := by
  split <;> assumption

private def loopLife (n : Nat) : ForInStep Monitor → Prop
  | .done a | .yield a => Life n a

private theorem branch_life {n} (p : Prop) [Decidable p] (x y : ForInStep Monitor)
    (left : loopLife n x) (right : loopLife n y) : loopLife n (if p then x else y) := by
  split <;> assumption

private theorem loop_life {n} {α : Type} (xs : List α) (a : Monitor)
    (f : α → Monitor → Id (ForInStep Monitor)) (old : Life n a)
    (keep : ∀ x b, Life n b → loopLife n (f x b)) :
    Life n (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact old
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := keep x a old
    cases tag : f x a with
    | done b => rw [tag] at next; exact next
    | yield b => rw [tag] at next; exact ih _ next

set_option maxHeartbeats 1600000 in
private theorem requestStep_life {n} (a : Monitor) (q e c r) (old : Life n a) :
    Life n ((obsFn% requestStep) a q e c r) := by
  unfold_obs requestStep
  dsimp only [Id.run, pure, bind]
  repeat' first
    | with_reducible exact old
    | with_reducible apply feed_life
    | with_reducible apply modify_life
    | split

private theorem fileStep_life {n} (a : Monitor) (e c r) (old : Life n a) :
    Life n ((obsFn% fileStep) a e c r) := by
  unfold_obs fileStep
  dsimp only [Id.run, pure, bind]
  repeat' first | exact old | apply feed_life | split

set_option maxHeartbeats 1600000 in
private theorem monitor_lifetimeMs_observe (m : Model) (a : Monitor) (e : Edge) :
    (observe m a e).session.lifetimeMs = a.session.lifetimeMs := by
  have old : Life a.session.lifetimeMs a := rfl
  unfold observe
  dsimp only [Id.run, pure, bind]
  generalize output : forIn (m := Id) (e.events.filterMap m.vsock.output) a _ = b
  have prior : Life a.session.lifetimeMs b := by
    rw [← output]
    apply loop_life _ _ _ old
    intro ev cur hcur
    cases ev <;> dsimp only [pure]
    all_goals repeat' first | with_reducible apply branch_life | exact hcur | exact accept_life _ _ hcur
  let reqs := (m.nsm.observe e).1
  let replies := (m.nsm.observe e).2
  by_cases queries : (!reqs.isEmpty) = true
  all_goals first | rw [ite_eq_left queries] | rw [ite_eq_right queries]
  all_goals
    generalize nsm : forIn (m := Id) replies _ _ = next
    have current : Life a.session.lifetimeMs next := by
      rw [← nsm]
      apply loop_life
      · exact prior
      exact fun _ _ before => feed_life _ _ before
    clear nsm
    repeat' first
      | with_reducible exact current
      | with_reducible apply feed_life
      | with_reducible apply requestStep_life
      | with_reducible apply fileStep_life
      | with_reducible apply life_if
      | split

end LifetimeConstancy

theorem monAt_lifetimeMs (m : Model) (h : List Edge) :
    (monAt m h).session.lifetimeMs = 500000 := by
  unfold monAt monitor
  suffices ∀ (init : Monitor) (es : List Edge),
      init.session.lifetimeMs = 500000 →
      (es.foldl (fun a e => {(observe m a e) with pos := a.pos + 1}) init).session.lifetimeMs = 500000 from
    this {} h rfl
  intro init es
  induction es generalizing init with
  | nil => intro hi; exact hi
  | cons e rest ih =>
    intro hi
    apply ih
    exact (monitor_lifetimeMs_observe m init e).trans hi

/-! ## Physical BSS accessibility and byte-level write frame -/

private theorem clock_buf_bss {h s w} (inv : Invariant installed h s w) :
    ∃ space m bp, s.external.space? ⟨0⟩ = some space ∧
      space.mappingAt? 0x447bb0 = some m ∧ m.backing = some bp ∧
      m.permissions.write = true ∧ m.permissions.read = true ∧
      bp < s.external.backing.nextPage ∧ m.kind = .privateAnonymous := by
  let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
  have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have bound : 0x447bb0 - 0x408000 < bss.memsz := by decide
  obtain ⟨space, m, bp, vm, page, back, perm, alloc, _⟩ :=
    inv.endpoint.refined.machine.images.segment member bound
  have eqAddr : bss.vaddr + (0x447bb0 - 0x408000) = 0x447bb0 := by decide
  rw [eqAddr] at page
  have wPerm : m.permissions.write = true := by
    rw [perm]; simp [bss, Loader.LoadSegment.permissions, Loader.PF_W]
  have rPerm : m.permissions.read = true := by
    rw [perm]; simp [bss, Loader.LoadSegment.permissions, Loader.PF_R]
  have kind := inv.endpoint.refined.machine.privateWrites.anonymous space vm _ m page wPerm
  exact ⟨space, m, bp, vm, page, back, wPerm, rPerm, alloc, kind⟩

private theorem page_full_write {sp : AddressSpace} {back : BackingStore} {a n : Nat}
    {m : AddressSpace.Mapping} (mapped : sp.mappingAt? a = some m)
    (access : m.kernelAllows .write = true) (allocated : m.backing.any back.allocated = true)
    (pos : n ≠ 0) (pages : BackingStore.pagesSpanned a n = 1)
    (fits : a + n ≤ (a / BackingStore.pageSize + 1) * BackingStore.pageSize) :
    sp.accessiblePrefix back .write a n = n := by
  change sp.mapping? (a / BackingStore.pageSize) = some m at mapped
  simp [AddressSpace.accessiblePrefix, pos, pages, AddressSpace.accessiblePrefix.go, mapped, access, allocated,
    Nat.min_eq_left fits]

private theorem pastEndStop?_full {k : KernelData} {id access a n sp}
    (vm : k.space? id = some sp) (acc : sp.accessiblePrefix k.backing access a n = n) :
    k.pastEndStop? id access a n = none := by
  unfold KernelData.pastEndStop?
  simp [vm, acc, guard, failure, Alternative.failure]

private theorem clock_buf_accessible {h s w} (inv : Invariant installed h s w) :
    ∃ space, s.external.space? ⟨0⟩ = some space ∧
      space.accessiblePrefix s.external.backing .write 0x447bb0 16 = 16 ∧
      s.external.pastEndStop? ⟨0⟩ .write 0x447bb0 16 = none := by
  obtain ⟨space, m, bp, vm, page, back, wPerm, _, alloc, _⟩ := clock_buf_bss inv
  have allows : m.kernelAllows .write = true := by
    cases state : m.fileState <;>
      simp [AddressSpace.Mapping.kernelAllows, AddressSpace.Mapping.present,
        AddressSpace.Permissions.allows, wPerm, back]
  have allocB : m.backing.any s.external.backing.allocated = true := by
    simp [back, BackingStore.allocated, alloc]
  have sp1 : BackingStore.pagesSpanned 0x447bb0 16 = 1 := by
    unfold BackingStore.pagesSpanned BackingStore.pageSize; omega
  have fits : 0x447bb0 + 16 ≤ (0x447bb0 / BackingStore.pageSize + 1) * BackingStore.pageSize := by
    unfold BackingStore.pageSize; omega
  have acc : space.accessiblePrefix s.external.backing .write 0x447bb0 16 = 16 :=
    page_full_write page allows allocB (by omega) sp1 fits
  exact ⟨space, vm, acc, pastEndStop?_full vm acc⟩

/-- Writing bytes through `AddressSpace.writeBytes` in a `SeparateBacking` address space
leaves every byte outside `[addr, addr + bytes.length)` untouched (both `readByte?` and
`LinuxUserProofs.Memory.byte`). -/
theorem writeBytes_frame_addr {space : AddressSpace} {backing written : BackingStore}
    {addr : Nat} {bytes : List UInt8}
    (sep : CryptoBridge.SeparateBacking space)
    (stored : space.writeBytes backing addr bytes = some written)
    {x : Nat} (away : ∀ j < bytes.length, x ≠ addr + j) :
    space.readByte? written .read x = space.readByte? backing .read x ∧
    LinuxUserProofs.Memory.byte space written x = LinuxUserProofs.Memory.byte space backing x := by
  unfold AddressSpace.writeBytes at stored
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at stored
  obtain ⟨_, _, rfl⟩ := stored
  change space.readByte? (bytes.zipIdx.foldl (fun b pair => space.writeByte b (addr + pair.2) pair.1) backing) .read x = _ ∧
    LinuxUserProofs.Memory.byte space (bytes.zipIdx.foldl (fun b pair => space.writeByte b (addr + pair.2) pair.1) backing) x = _
  apply List.foldlRecOn
    (motive := fun b : BackingStore =>
      space.readByte? b .read x = space.readByte? backing .read x ∧
      LinuxUserProofs.Memory.byte space b x = LinuxUserProofs.Memory.byte space backing x)
    bytes.zipIdx (fun b pair => space.writeByte b (addr + pair.2) pair.1) ⟨rfl, rfl⟩
  rintro prev ⟨hread, hbyte⟩ ⟨val, j⟩ mem
  have lt : j < bytes.length := (List.mem_zipIdx' mem).1
  have neq : x ≠ addr + j := away j lt
  unfold AddressSpace.writeByte
  cases res1 : space.resolve (addr + j) with
  | none => exact ⟨hread, hbyte⟩
  | some triple1 =>
    obtain ⟨m1, p1, off1⟩ := triple1
    have off1_lt : off1 < BackingStore.pageSize := by
      unfold AddressSpace.resolve at res1
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at res1
      obtain ⟨_, _, _, _, h3⟩ := res1
      obtain ⟨_, _, rfl⟩ := Prod.mk.inj h3
      exact Nat.mod_lt _ (by decide)
    have loc1 : LinuxUserProofs.Memory.location space (addr + j) = some (p1, off1) := by
      simp [LinuxUserProofs.Memory.location, res1]
    constructor
    · rw [← hread]
      unfold AddressSpace.readByte?
      cases res2 : space.resolve x with
      | none => rfl
      | some triple2 =>
        obtain ⟨m2, p2, off2⟩ := triple2
        have off2_lt : off2 < BackingStore.pageSize := by
          unfold AddressSpace.resolve at res2
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at res2
          obtain ⟨_, _, _, _, h3⟩ := res2
          obtain ⟨_, _, rfl⟩ := Prod.mk.inj h3
          exact Nat.mod_lt _ (by decide)
        have loc2 : LinuxUserProofs.Memory.location space x = some (p2, off2) := by
          simp [LinuxUserProofs.Memory.location, res2]
        have nePair : (p1, off1) ≠ (p2, off2) := by
          intro same
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          exact neq (sep x (addr + j) (p1, off1) loc2 loc1)
        simp only [Option.bind_eq_bind, Option.bind_some]
        split
        · congr 1
          rw [LinuxUserProofs.Memory.read_write prev p1 off1 p2 off2 val off1_lt off2_lt]
          simp [nePair]
        · rfl
    · rw [← hbyte]
      unfold LinuxUserProofs.Memory.byte
      cases loc2 : LinuxUserProofs.Memory.location space x with
      | none => rfl
      | some pair2 =>
        obtain ⟨p2, off2⟩ := pair2
        have off2_lt : off2 < BackingStore.pageSize := LinuxUserProofs.Memory.location_offset space x p2 off2 loc2
        have nePair : (p1, off1) ≠ (p2, off2) := by
          intro same
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
          exact neq (sep x (addr + j) (p1, off1) loc2 loc1)
        dsimp only
        rw [LinuxUserProofs.Memory.read_write prev p1 off1 p2 off2 val off1_lt off2_lt]
        simp [nePair]

/-! ## Physical dispatch of `clock_gettime(CLOCK_MONOTONIC, 0x447bb0)` -/

private theorem readAnswer_ok_frame {ctx c' : Context} {a : Answer}
    (h : readAnswer.run ctx = .ok (a, c')) :
    c'.kernel = ctx.kernel ∧ c'.events = ctx.events ∧ c'.failedGrowths = ctx.failedGrowths := by
  cases ctx with | mk k ans ev fg cpu =>
  cases ans with
  | nil => cases h
  | cons x xs =>
    cases h
    exact ⟨rfl, rfl, rfl⟩

private theorem readAnswer_packet_error {ctx : Context} {err : Stop}
    (h : readAnswer.run ctx = .error err) :
    err = .input .missing ∨ err = .input .invalid := by
  cases ctx with | mk k ans ev fg cpu =>
  cases ans with
  | nil =>
    cases h
    exact .inl rfl
  | cons x xs => cases h

private theorem sysM_bind_ok {α β : Type} {m : SysM α} {f : α → SysM β} {c c' : Context} {b : β}
    (h : (m >>= f).run c = .ok (b, c')) :
    ∃ a mid, m.run c = .ok (a, mid) ∧ (f a).run mid = .ok (b, c') := by
  rw [StateT.run_bind] at h
  cases hm : m.run c with
  | error e => rw [hm] at h; cases h
  | ok p => rw [hm] at h; exact ⟨p.1, p.2, rfl, h⟩

private theorem sysM_bind_error {α β : Type} {m : SysM α} {f : α → SysM β} {c : Context} {err : Stop}
    (h : (m >>= f).run c = .error err) :
    m.run c = .error err ∨ ∃ a mid, m.run c = .ok (a, mid) ∧ (f a).run mid = .error err := by
  rw [StateT.run_bind] at h
  cases hm : m.run c with
  | error e => rw [hm] at h; cases h; exact .inl rfl
  | ok p => rw [hm] at h; exact .inr ⟨p.1, p.2, rfl, h⟩

private theorem readTime_mon_frame {ctx mid : Context} {ts : TimeSpec}
    (ran : (Time.readTime .monotonic).run ctx = .ok (ts, mid)) :
    ∃ time, mid.kernel = {ctx.kernel with time} ∧ mid.events = ctx.events ∧
      mid.failedGrowths = ctx.failedGrowths := by
  unfold Time.readTime at ran
  obtain ⟨a1, c1, h1, ran⟩ := sysM_bind_ok ran
  cases a1 <;> try (cases ran)
  have eq1 := readAnswer_ok_frame h1
  obtain ⟨a2, c2, h2, ran⟩ := sysM_bind_ok ran
  cases a2 <;> try (cases ran)
  have eq2 := readAnswer_ok_frame h2
  dsimp only at ran
  split at ran
  · cases ran
  · rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
    cases hobs : c2.kernel.time.observe Clock.monotonic _ with
    | none => rw [hobs] at ran; cases ran
    | some state =>
      rw [hobs] at ran
      cases ran
      exact ⟨state, by rw [eq2.1, eq1.1], eq2.2.1.trans eq1.2.1, eq2.2.2.trans eq1.2.2⟩

private theorem readTime_packet_error {ctx : Context} {err : Stop}
    (ran : (Time.readTime .monotonic).run ctx = .error err) :
    err = .input .missing ∨ err = .input .invalid := by
  unfold Time.readTime at ran
  rcases sysM_bind_error ran with h1 | ⟨a1, c1, h1, ran⟩
  · exact readAnswer_packet_error h1
  · cases a1 <;> try (cases ran; exact .inr rfl)
    rcases sysM_bind_error ran with h2 | ⟨a2, c2, h2, ran⟩
    · exact readAnswer_packet_error h2
    · cases a2 <;> try (cases ran; exact .inr rfl)
      dsimp only at ran
      split at ran
      · cases ran; exact .inr rfl
      · rw [StateT.run_bind, StateT.run_get, pure_bind] at ran
        cases hobs : c2.kernel.time.observe Clock.monotonic _ with
        | none => rw [hobs] at ran; cases ran; exact .inr rfl
        | some state => rw [hobs] at ran; cases ran

private theorem checkStackGrowth_noop {task : Task} {space : AddressSpace}
    {access : AddressSpace.Access} {addr len : Nat} {c : Context}
    (vm : c.kernel.space? task.space = some space)
    (acc : space.accessiblePrefix c.kernel.backing access addr len = len) :
    ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task access addr len).run c =
      .ok ((), c) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only
  rw [vm]
  dsimp only
  rw [acc]
  simp only [beq_self_eq_true, ite_true]
  rfl

private theorem readClock_1 :
    (privconst% LinuxUser.Syscalls.Time.ClockGettime LinuxUser.Syscalls.Time.ClockGettime.readClock) 1 =
      pure (some Clock.monotonic) := rfl

private theorem clock_body_outcome {h s w} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    {space : AddressSpace}
    (vm : s.external.space? ⟨0⟩ = some space)
    (acc : space.accessiblePrefix s.external.backing .write 0x447bb0 16 = 16)
    (noPast : s.external.pastEndStop? ⟨0⟩ .write 0x447bb0 16 = none)
    (ctx : Context) (hk : ctx.kernel = s.external) (hev : ctx.events = []) :
    (∀ err, (Time.ClockGettime.execute ⟨1, 0x447bb0⟩).run ctx = .error err →
      err = .input .missing ∨ err = .input .invalid) ∧
    (∀ v mid, (Time.ClockGettime.execute ⟨1, 0x447bb0⟩).run ctx = .ok (v, mid) →
      (v = 0 ∨ v = Errno.EFAULT.result) ∧ mid.events = [] ∧
      ∃ t' bytes b', bytes.length ≤ 16 ∧
        space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
        mid.kernel = {s.external with time := t', backing := b'}) := by
  have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have curTask : s.external.currentTask? = some call.task := by
    simp [KernelData.currentTask?, call.selected, oldTask]
  have taskSp : call.task.space = ⟨0⟩ :=
    inv.endpoint.refined.machine.images.taskSpace call.task oldTask
  have priv : Files.PrivatePages (fun _ : BackingStore.PageId => False) s.external :=
    ⟨inv.endpoint.refined.machine.privateWrites.anonymous, fun _ _ _ _ _ _ _ _ h => h⟩
  have write_step (c1 : Context) (t' : TimeState) (hc1k : c1.kernel = {s.external with time := t'})
      (hc1e : c1.events = []) (ts : TimeSpec) :
      (∀ err, (writeUserBytes 0x447bb0 ts.encode).run c1 = .error err →
        err = .input .missing ∨ err = .input .invalid) ∧
      (∀ ok mid, (writeUserBytes 0x447bb0 ts.encode).run c1 = .ok (ok, mid) →
        mid.events = [] ∧
        ∃ bytes b', bytes.length ≤ 16 ∧
          space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
          mid.kernel = {s.external with time := t', backing := b'}) := by
    have tsLen : ts.encode.length = 16 := by
      unfold TimeSpec.encode
      simp
    have cur1 : c1.kernel.currentTask? = some call.task := by rw [hc1k]; exact curTask
    have vm1 : c1.kernel.space? ⟨0⟩ = some space := by rw [hc1k]; exact vm
    have noPast1 : c1.kernel.pastEndStop? ⟨0⟩ .write 0x447bb0 16 = none := by rw [hc1k]; exact noPast
    have acc1 : space.accessiblePrefix c1.kernel.backing .write 0x447bb0 16 = 16 := by rw [hc1k]; exact acc
    have checkNoop (c2 : Context) (hc2k : c2.kernel = c1.kernel) :
        (checkUserAccess .write 0x447bb0 16).run c2 = .ok ((), c2) := by
      unfold checkUserAccess checkUserAccessFor
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hc2k, cur1, taskSp, noPast1,
        Option.isSome_none, Bool.false_eq_true, ite_false]
      exact checkStackGrowth_noop (by rw [hc2k, taskSp]; exact vm1) (by rw [hc2k]; exact acc1)
    have shortCheck (n : Nat) (c2 : Context) :
        (∀ err, (checkShortCopyFault n 16).run c2 = .error err →
          err = .input .missing ∨ err = .input .invalid) ∧
        (∀ u c3, (checkShortCopyFault n 16).run c2 = .ok (u, c3) →
          c3.kernel = c2.kernel ∧ c3.events = c2.events) := by
      unfold checkShortCopyFault
      split
      · constructor
        · intro err herr
          rcases sysM_bind_error herr with h | ⟨a, c3, h, herr⟩
          · exact readAnswer_packet_error h
          · cases a <;> try (cases herr; exact .inr rfl)
            rename_i errno
            dsimp only at herr
            by_cases he : errno = Errno.EFAULT
            · subst he; cases herr
            · have hne : (errno != Errno.EFAULT) = true := by simp [bne_iff_ne, he]
              rw [ite_eq_left hne] at herr
              cases herr; exact .inr rfl
        · intro _ c3 hok
          obtain ⟨a, c4, h, hok⟩ := sysM_bind_ok hok
          cases a <;> try (cases hok)
          rename_i errno
          dsimp only at hok
          by_cases he : errno = Errno.EFAULT
          · subst he
            cases hok
            have eq := readAnswer_ok_frame h
            exact ⟨eq.1, eq.2.1⟩
          · have hne : (errno != Errno.EFAULT) = true := by simp [bne_iff_ne, he]
            rw [ite_eq_left hne] at hok
            cases hok
      · exact ⟨(fun _ h => by cases h), (fun _ c3 h => by cases h; exact ⟨rfl, rfl⟩)⟩
    have addrLe : (0x447bb0 : BitVec 64).toNat ≤ LinuxUser.Syscalls.Memory.Range.taskSize := by decide
    have addrNotGt : ¬ (0x447bb0 > LinuxUser.Syscalls.Memory.Range.taskSize) := by decide
    have minEq : min ts.encode.length (LinuxUser.Syscalls.Memory.Range.taskSize - (0x447bb0 : BitVec 64).toNat) = 16 := by
      rw [tsLen]; decide
    have minEqNat : min ts.encode.length (LinuxUser.Syscalls.Memory.Range.taskSize - 0x447bb0) = 16 := minEq
    have withCount (count : Nat) (c2 : Context) (hc2k : c2.kernel = c1.kernel) (hc2e : c2.events = []) :
        (∀ err, (writeUserBytesWithCount 0x447bb0 ts.encode count false).run c2 = .error err →
          err = .input .missing ∨ err = .input .invalid) ∧
        (∀ ok mid, (writeUserBytesWithCount 0x447bb0 ts.encode count false).run c2 = .ok (ok, mid) →
          mid.events = [] ∧
          ∃ bytes b', bytes.length ≤ 16 ∧
            space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
            mid.kernel = {s.external with time := t', backing := b'}) := by
      have stepEq : (writeUserBytesWithCount 0x447bb0 ts.encode count false).run c2 =
          (if count > 16 then .error (.input .invalid)
           else match c2.kernel.copyToUser 0x447bb0 (ts.encode.take count) with
           | none => .error (.input .invalid)
           | some copied =>
             (do checkShortCopyFault count 16; setKernel copied; pure (count == 16)).run c2) := by
        have hcond : (decide ((0x447bb0 : BitVec 64).toNat ≤ LinuxUser.Syscalls.Memory.Range.taskSize) &&
            (!false || AddressSpace.isUserRange (0x447bb0 : BitVec 64).toNat ts.encode.length)) = true := by
          rw [decide_eq_true addrLe]; rfl
        have hgt : (decide (0x447bb0 > LinuxUser.Syscalls.Memory.Range.taskSize) ||
            (false && !AddressSpace.isUserRange 0x447bb0 ts.encode.length)) = false := by
          rw [decide_eq_false addrNotGt]; rfl
        have hcurSp : c2.kernel.currentSpace? = some space := by
          unfold KernelData.currentSpace?; rw [hc2k, cur1]; simp [taskSp, vm1]
        have hacc2 : space.accessiblePrefix c2.kernel.backing .write 0x447bb0 16 = 16 := by
          rw [hc2k]; exact acc1
        have hspRun : getAddressSpace.run c2 = .ok (space, c2) := by
          unfold getAddressSpace
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hcurSp]
          rfl
        have hStBind : ∀ {α β} (m : SysM α) (f : α → SysM β) (c : Context),
            (StateT.bind m f).run c = (m.run c).bind (fun p => (f p.1).run p.2) := fun _ _ _ => rfl
        -- lean-x86: `writeUserBytesWithCount` is `writeUserBytesEnd` compared with
        -- `.completed`; the copy itself is the old body with a `CopyEnd` result.
        have endEq : (writeUserBytesEnd 0x447bb0 ts.encode count false).run c2 =
            (if count > 16 then .error (.input .invalid)
             else match c2.kernel.copyToUser 0x447bb0 (ts.encode.take count) with
             | none => .error (.input .invalid)
             | some copied =>
               (do checkShortCopyFault count 16; setKernel copied; pure (if count == ts.encode.length then CopyEnd.completed else if count < 16 then CopyEnd.environmentFault else CopyEnd.memoryFault)).run c2) := by
          unfold writeUserBytesEnd
          rw [ite_eq_left hcond]
          rw [StateT.run_bind, minEq, show (0x447bb0 : BitVec 64).toNat = 0x447bb0 from rfl, checkNoop c2 hc2k]
          dsimp only [bind, Except.bind]
          rw [hStBind, show (get : SysM Context).run c2 = .ok (c2, c2) from rfl]
          dsimp only [Except.bind]
          rw [hStBind, hspRun]
          dsimp only [Except.bind]
          rw [ite_eq_right (by rw [hgt]; decide)]
          split
          · rfl
          · cases c2.kernel.copyToUser 0x447bb0 (ts.encode.take count) with
            | none => rfl
            | some copied =>
              dsimp only
              rw [hacc2]
        have flag : ((if count == ts.encode.length then CopyEnd.completed
            else if count < 16 then CopyEnd.environmentFault else CopyEnd.memoryFault) == CopyEnd.completed) =
              (count == 16) := by
          rw [tsLen]
          by_cases c16 : count = 16
          · subst c16; decide
          · have ne : (count == 16) = false := by simpa using c16
            rw [ne]
            simp only [Bool.false_eq_true, if_false]
            split <;> decide
        unfold writeUserBytesWithCount
        rw [StateT.run_bind, endEq]
        by_cases big : count > 16
        · rw [if_pos big, if_pos big]; rfl
        · rw [if_neg big, if_neg big]
          cases c2.kernel.copyToUser 0x447bb0 (ts.encode.take count) with
          | none => rfl
          | some copied =>
            dsimp only
            rw [← flag]
            simp only [StateT.run_bind]
            cases (checkShortCopyFault count 16).run c2 <;> rfl
      rw [stepEq]
      split
      · exact ⟨(fun _ h => by cases h; exact .inr rfl), (fun _ _ h => by cases h)⟩
      · cases hcopy : c2.kernel.copyToUser 0x447bb0 (ts.encode.take count) with
        | none => exact ⟨(fun _ h => by cases h; exact .inr rfl), (fun _ _ h => by cases h)⟩
        | some copied =>
          have hcopy' : ({s.external with time := t'} : KernelData).copyToUser 0x447bb0 (ts.encode.take count) = some copied := by
            rw [← hc1k, ← hc2k]; exact hcopy
          have priv1 : Files.PrivatePages (fun _ : BackingStore.PageId => False) {s.external with time := t'} :=
            ⟨priv.anonymous, priv.disjoint⟩
          have cur1' : ({s.external with time := t'} : KernelData).currentTask? = some call.task := curTask
          obtain ⟨copiedEq, _, _⟩ := Files.private_copy_memory priv1 cur1' taskSp hcopy'
          have lenTake : (ts.encode.take count).length ≤ 16 := by
            rw [List.length_take, tsLen]; exact Nat.min_le_right _ _
          have written : space.writeBytes s.external.backing 0x447bb0 (ts.encode.take count) = some copied.backing := by
            have keep : ({s.external with time := t'} : KernelData).copyFilePages ⟨0⟩ 0x447bb0 (ts.encode.take count).length =
                {s.external with time := t'} := by
              unfold KernelData.copyFilePages
              split
              · rfl
              · rename_i hne
                have pos : 0 < (ts.encode.take count).length := Nat.pos_of_ne_zero hne
                have sp1 : BackingStore.pagesSpanned 0x447bb0 (ts.encode.take count).length = 1 := by
                  unfold BackingStore.pagesSpanned BackingStore.pageSize
                  omega
                rw [sp1]
                unfold KernelData.copyFilePages.go
                obtain ⟨sp0, m0, bp0, vm0, page0, back0, w0, _, _, kind0⟩ := clock_buf_bss inv
                cases Option.some.inj (vm0.symm.trans vm)
                have mp0 : space.mapping? (0x447bb0 / KernelData.pageSize) = some m0 := page0
                have spCopyNone : space.copyFilePage s.external.backing (0x447bb0 / KernelData.pageSize) = none := by
                  unfold AddressSpace.copyFilePage
                  simp [mp0, kind0]
                have kfNone : ({s.external with time := t'} : KernelData).copyFilePage ⟨0⟩ (0x447bb0 / KernelData.pageSize) = none := by
                  unfold KernelData.copyFilePage
                  simp only [show ({s.external with time := t'} : KernelData).space? ⟨0⟩ = some space from vm,
                    Option.bind_eq_bind, Option.bind_some, spCopyNone, Option.bind_none]
                rw [kfNone]
                simp only [Option.getD_none, KernelData.copyFilePages.go]
                split
                · rfl
                · split
                  · rfl
                  · split <;> rfl
            unfold KernelData.copyToUser at hcopy'
            have curSp : ({s.external with time := t'} : KernelData).currentSpace? = some space := by
              unfold KernelData.currentSpace?; rw [cur1']; simp [taskSp]; exact vm
            simp only [cur1', taskSp, keep, curSp, Option.bind_eq_bind, Option.bind_some] at hcopy'
            cases hw : space.writeBytes s.external.backing 0x447bb0 (ts.encode.take count) with
            | none => rw [hw] at hcopy'; cases hcopy'
            | some b =>
              rw [hw] at hcopy'
              simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at hcopy'
              rw [← hcopy']
          constructor
          · intro err herr
            dsimp only at herr
            rcases sysM_bind_error herr with hs | ⟨_, c3, hs, herr⟩
            · exact (shortCheck count c2).1 err hs
            · cases herr
          · intro ok mid hok
            dsimp only at hok
            obtain ⟨_, c3, hs, hok⟩ := sysM_bind_ok hok
            cases hok
            have ev3 := ((shortCheck count c2).2 () c3 hs).2.trans hc2e
            exact ⟨ev3, ts.encode.take count, copied.backing, lenTake, written, copiedEq⟩
    constructor
    · intro err herr
      unfold writeUserBytes at herr
      rcases sysM_bind_error herr with h | ⟨a, c2, h, herr⟩
      · exact readAnswer_packet_error h
      · cases a <;> try (cases herr; exact .inr rfl)
        have eq2 := readAnswer_ok_frame h
        exact (withCount _ c2 eq2.1 (eq2.2.1.trans hc1e)).1 err herr
    · intro ok mid hok
      unfold writeUserBytes at hok
      obtain ⟨a, c2, h, hok⟩ := sysM_bind_ok hok
      cases a <;> try (cases hok)
      have eq2 := readAnswer_ok_frame h
      exact (withCount _ c2 eq2.1 (eq2.2.1.trans hc1e)).2 ok mid hok
  have execEq : (Time.ClockGettime.execute ⟨1, 0x447bb0⟩).run ctx =
      (match ctx.answers.head? with
       | some (Answer.error _) => Except.error (.input .invalid)
       | _ =>
         (do
           let time ← Time.readTime .monotonic
           if Clock.monotonic.mayRead time = true then
             return if ← writeUserBytes 0x447bb0 time.encode then 0 else Errno.EFAULT.result
           else throw (Stop.input .invalid)).run ctx) := by
    -- lean-x86: the reading goes through `Choice.read`, which refuses a leading error
    -- for an always-present clock and checks `mayRead` after `readTime`.
    unfold Time.ClockGettime.execute Time.ClockGettime.Choice.read readLeadingError? peekError? peekAnswer?
    have h1 : ((1 : BitVec 32).toInt < 0) = false := by decide
    have h2 : (decide (16 ≤ (1 : Nat)) && decide ((1 : Nat) ≤ 23)) = false := by decide
    simp only [h1, Bool.false_eq_true, ite_false, show (1 : BitVec 32).toNat = 1 from rfl, h2,
      readClock_1, StateT.run_bind, StateT.run_pure, StateT.run_get, pure_bind]
    cases hd : ctx.answers.head?
    case some a =>
      cases a
      case error e => rfl
      all_goals
        dsimp only
        simp only [StateT.run_pure, pure_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun x => ?_
        by_cases m : Clock.monotonic.mayRead x.fst = true
        · rw [dif_pos m, if_pos m]; rfl
        · rw [dif_neg m, if_neg m]; rfl
    dsimp only
    simp only [StateT.run_pure, pure_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun x => ?_
    by_cases m : Clock.monotonic.mayRead x.fst = true
    · rw [dif_pos m, if_pos m]; rfl
    · rw [dif_neg m, if_neg m]; rfl
  rw [execEq]
  have runNonErr :
      (∀ err, (do let time ← Time.readTime .monotonic
                  if Clock.monotonic.mayRead time = true then
                    return if ← writeUserBytes 0x447bb0 time.encode then 0 else Errno.EFAULT.result
                  else throw (Stop.input .invalid)).run ctx = .error err →
        err = .input .missing ∨ err = .input .invalid) ∧
      (∀ v mid, (do let time ← Time.readTime .monotonic
                    if Clock.monotonic.mayRead time = true then
                      return if ← writeUserBytes 0x447bb0 time.encode then 0 else Errno.EFAULT.result
                    else throw (Stop.input .invalid)).run ctx = .ok (v, mid) →
        (v = 0 ∨ v = Errno.EFAULT.result) ∧ mid.events = [] ∧
        ∃ t' bytes b', bytes.length ≤ 16 ∧
          space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
          mid.kernel = {s.external with time := t', backing := b'}) := by
    constructor
    · intro err herr
      rcases sysM_bind_error herr with ht | ⟨ts, c1, ht, herr⟩
      · exact readTime_packet_error ht
      · obtain ⟨t', hk1, he1, _⟩ := readTime_mon_frame ht
        split at herr
        · rcases sysM_bind_error herr with hw | ⟨ok, c2, hw, herr⟩
          · exact (write_step c1 t' (hk1.trans (by rw [hk])) (he1.trans hev) ts).1 err hw
          · cases herr
        · cases herr; exact .inr rfl
    · intro v mid hok
      obtain ⟨ts, c1, ht, hok⟩ := sysM_bind_ok hok
      obtain ⟨t', hk1, he1, _⟩ := readTime_mon_frame ht
      split at hok
      · obtain ⟨ok, c2, hw, hok⟩ := sysM_bind_ok hok
        cases hok
        obtain ⟨ev2, bytes, b', lenLe, stored, k2⟩ :=
          (write_step c1 t' (hk1.trans (by rw [hk])) (he1.trans hev) ts).2 ok mid hw
        exact ⟨by cases ok <;> simp, ev2, t', bytes, b', lenLe, stored, k2⟩
      · cases hok
  cases ctx.answers.head? with
  | none => exact runNonErr
  | some a =>
    cases a with
    | error _ => exact ⟨(fun _ h => by cases h; exact .inr rfl), (fun _ _ h => by cases h)⟩
    | _ => exact runNonErr

private theorem growingStacks_single_step {α : Type} (body : SysM α) (ctx : Context)
    (notGrow : ∀ e, body.run {ctx with failedGrowths := some []} = .error e →
      ∀ sp st cnt rem, e ≠ .input (.grewStack sp st cnt rem)) :
    (∀ e, body.run {ctx with failedGrowths := some []} = .error e →
      (growingStacks body).run ctx = .error e) ∧
    (∀ v mid, body.run {ctx with failedGrowths := some []} = .ok (v, mid) →
      (growingStacks body).run ctx = .ok (v, {mid with failedGrowths := ctx.failedGrowths})) := by
  have unfoldGrow : (growingStacks body).run ctx =
      (privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom)
        body ctx (ctx.answers.length + 1) ctx.kernel ctx.answers := rfl
  constructor
  · intro e herr
    rw [unfoldGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.growingStacksFrom))))
    rw [herr]
    cases e with
    | input re =>
      cases re with
      | grewStack sp st cnt rem => exact (notGrow _ herr sp st cnt rem rfl).elim
      | _ => rfl
    | _ => rfl
  · intro v mid hok
    rw [unfoldGrow]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.growingStacksFrom))))
    rw [hok]

private theorem pending_phase {k : KernelData} {tid : Tid} (call : KernelData.PendingSyscall k tid) :
    call.task.phase = .syscall call.entry := by
  have h : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
  generalize call.entry = e at h ⊢
  generalize call.task.phase = ph at h ⊢
  cases ph <;> simp [Task.Phase.syscallEntry?] at h
  exact congrArg Task.Phase.syscall h

/-- Full kernel and CPU dispatch for PID 1's `clock_gettime(CLOCK_MONOTONIC, 0x447bb0)` reply. -/
theorem clock_reply_dispatch {h s w u es answers} (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 228)
    (arg1 : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (arg2 : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (noNotify : call.task.rseqNotify = false)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ space v t' bytes b',
      s.external.space? ⟨0⟩ = some space ∧
      (v = 0 ∨ v = Errno.EFAULT.result) ∧
      bytes.length ≤ 16 ∧
      space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
      let k' : KernelData := {s.external with time := t', backing := b'}
      u = VM.returned s call.entry v (k'.setTask pid1 {call.task with phase := .user}) ∧
      es = [] ∧
      (Edge.mk s (.reply answers) u es).call =
        some ⟨pid1, 228, Engine.syscallArguments call.entry.context, some v.toInt⟩ := by
  have allow := inv.endpoint.pid1Process.seccomp call
  have step' := step
  simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
    ite_false, pending, Engine.replySyscall, allow, nr] at step'
  cases hexec : Syscalls.execute s.external 228 (Engine.syscallArguments call.entry.context)
      answers (Engine.cpuInfo P) with
  | error stop => rw [hexec] at step'; cases stop <;> contradiction
  | ok r =>
    rw [hexec] at step'
    obtain ⟨space, vm, acc, noPast⟩ := clock_buf_accessible inv
    have dec : Time.ClockGettime.Arguments.decode (Engine.syscallArguments call.entry.context) =
        ⟨1, 0x447bb0⟩ := by
      unfold Time.ClockGettime.Arguments.decode
      rw [arg1, arg2]; rfl
    have lookup : Syscalls.catalog.lookup 228 =
        some (Handler.returning fun a =>
          growingStacks (Time.ClockGettime.execute (Time.ClockGettime.Arguments.decode a))) := rfl
    unfold Syscalls.execute at hexec
    rw [lookup] at hexec
    simp only [Handler.returning] at hexec
    rw [dec] at hexec
    unfold Syscalls.runOutcome at hexec
    dsimp only [bind, Except.bind] at hexec
    let ctx0 : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
    have bodyFacts := clock_body_outcome inv (call := call) vm acc noPast
      {ctx0 with failedGrowths := some []} rfl rfl
    have growHelpers := growingStacks_single_step (Time.ClockGettime.execute ⟨1, 0x447bb0⟩) ctx0 (by
      intro err rejected sp st cnt rem
      rcases bodyFacts.1 err rejected with rfl | rfl <;> intro different <;> cases different)
    have growStep : ∃ v mid,
        (growingStacks (Time.ClockGettime.execute ⟨1, 0x447bb0⟩)).run ctx0 = .ok (v, mid) ∧
        (v = 0 ∨ v = Errno.EFAULT.result) ∧ mid.events = [] ∧
        ∃ t' bytes b', bytes.length ≤ 16 ∧
          space.writeBytes s.external.backing 0x447bb0 bytes = some b' ∧
          mid.kernel = {s.external with time := t', backing := b'} := by
      cases hrun : (Time.ClockGettime.execute ⟨1, 0x447bb0⟩).run {ctx0 with failedGrowths := some []} with
      | error e =>
        have bad := growHelpers.1 e hrun
        have relBad : (withDriverReleaseOnReturn (Outcome.returns <$> growingStacks (Time.ClockGettime.execute ⟨1, 0x447bb0⟩))).run ctx0 = .error e := by
          unfold withDriverReleaseOnReturn
          have mapBad : (Outcome.returns <$> growingStacks (Time.ClockGettime.execute ⟨1, 0x447bb0⟩)).run ctx0 = .error e := by
            rw [StateT.run_map, bad]; rfl
          rw [StateT.run_bind, mapBad]; rfl
        rw [relBad] at hexec; cases hexec
      | ok p =>
        rcases p with ⟨v, mid⟩
        obtain ⟨hv, hev, t', bytes, b', lenLe, stored, hk⟩ := bodyFacts.2 v mid hrun
        exact ⟨v, {mid with failedGrowths := none}, growHelpers.2 v mid hrun, hv, hev, t', bytes, b', lenLe, stored, hk⟩
    obtain ⟨v, mid, growOk, hv, hev, t', bytes, b', lenLe, stored, hk⟩ := growStep
    have midKvm : mid.kernel.allKvmReferenced = true :=
      ({ files := by rw [hk]; exact inv.endpoint.noKvm.files
         vms := by rw [hk]; exact inv.endpoint.noKvm.vms } : VM.NoKvm mid.kernel).allKvmReferenced
    have midCur : mid.kernel.currentTask?.isSome = true := by
      have hc : mid.kernel.current = some pid1 := by rw [hk]; exact call.selected
      have ht : mid.kernel.task? pid1 = some call.task := by rw [hk]; exact Option.get_mem call.present
      simp [KernelData.currentTask?, hc, ht]
    have bodyOk : ((Outcome.returns <$> growingStacks (Time.ClockGettime.execute ⟨1, 0x447bb0⟩))).run ctx0 =
        .ok (.returns v, mid) := by
      rw [StateT.run_map, growOk]; rfl
    have releaseOk := VM.withDriverReleaseOnReturn_run_returns _ ctx0 mid v bodyOk midKvm midCur
    rw [releaseOk] at hexec
    dsimp only at hexec
    split at hexec
    · cases hexec
    · cases hexec
      let k' : KernelData := {s.external with time := t', backing := b'}
      have hk' : mid.kernel = k' := hk
      have noRestart : Syscalls.Errno.restartCode? v = none := by
        rcases hv with rfl | rfl
        · exact VM.restartCode?_eq_none_of_lt (by decide)
        · exact VM.not_restart_of (P := fun e => e = Errno.EFAULT) rfl (by decide)
      simp only [Engine.completeSyscall, Rseq.guardTransition] at step'
      split at step'
      · simp only [noRestart, Option.isSome_none, Bool.false_eq_true, ite_false] at step'
        have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
        have oldPhase : call.task.phase = .syscall call.entry := pending_phase call
        obtain ⟨call', hpend', htask', hentry'⟩ :=
          pendingSyscall?_of (k := mid.kernel) (t := pid1) (by rw [hk']; exact call.selected)
            (by rw [hk']; exact oldTask) oldPhase
        rw [hpend'] at step'
        simp only [hentry'] at step'
        let ret := Engine.resumeSyscall {s with external := mid.kernel} call'
          (Engine.returnFromSyscall call.entry v)
        have retEq : ret = VM.returned s call.entry v (k'.setTask pid1 {call.task with phase := .user}) := by
          simp [ret, Engine.resumeSyscall, Engine.returnFromSyscall, VM.returned,
            Machine.ThreadContext.installUser, Machine.ThreadContext.install, hk', htask']
        have retTask : ret.external.task? pid1 = some {call.task with phase := .user} := by
          rw [retEq]
          simp [VM.returned, task?_setTask]
        have sigQuiet : ({call.task with phase := .user} : Task).signalPending = false := by
          change call.task.signalPending = false
          exact inv.endpoint.pid1Quiet.not_pending oldTask
        change Engine.deliverSignals P ret pid1 mid.events = .next u es at step'
        rw [VM.deliverSignals_quiet (by simp [retTask, sigQuiet]) (by simp [retTask, noNotify]) _ none] at step'
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj step'
        refine ⟨space, v, t', bytes, b', vm, hv, lenLe, stored, retEq, hev, ?_⟩
        have capRax : (Machine.ThreadContext.capture ret).get .rax = v := by
          rw [retEq]
          change (call.entry.complete v).get .rax = v
          simp [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
        simp only [Edge.call, call.selected, pending, retTask, nr, capRax,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
        rfl
      · cases step'

/-! ## `GateInstruction` at the `clock_gettime` wrapper RET (`0x40032a`) -/

private noncomputable def clockRetLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400310.fn, Img.place_f_400310⟩, 2, 8, Img.Fn.f_400310.b2 Img.place_f_400310⟩

private theorem clock_ret_locate : Control.locate 0x40032a = some clockRetLocation := by kernel_rfl

private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by simpa using List.all_eq_true.mp check c mem

private theorem clock_ret_instruction {s : KernelState} {tsc pfp} (pc : s.RIP = 0x40032a)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  refine ⟨⟨clockRetLocation, pc ▸ clock_ret_locate, ?_⟩, fun _ => mid.of_inputs, ?_⟩
  · intro t view j
    have same := view
    have rip : t.RIP = 0x40032a := same.rip.trans pc
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    have pre : ForAllInputs (DataRetPre 0x40032a) (attemptState t j.bits) :=
      (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
        ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩
    rw [rip]
    simp [clockRetLocation, Img.Fn.f_400310.b2, Control.guards,
      show Img.place_f_400310.pc Img.Fn.f_400310.code 8 = 0x40032a from rfl]
    refine ⟨pre, writesOk_noMem ?_⟩
    exact writes_not_mem (by kernel_rfl)
  · intro repeated
    rw [next.ready.repeatClear] at repeated
    contradiction

/-! ## Monitor step and `AttemptRefinement` for `clock_gettime` (228) -/

private theorem feed_starting_fields {a : Monitor} {keys i} {input : Input}
    (phase : a.session.phase = .starting keys i)
    (nextNotStarting : ∀ k' j', (Spec.Gate.step a.session input).phase ≠ .starting k' j') :
    (obsFn% feed) a input = {a with session := Spec.Gate.step a.session input} := by
  rw [obsFn% feed.eq_def]
  simp only [Id.run, phase]
  cases hp : (Spec.Gate.step a.session input).phase with
  | starting k' j' => exact (nextNotStarting k' j' hp).elim
  | _ => rfl

private theorem step_starting_not_starting (s : Session) (keys : Keys) (i : Nat)
    (phase : s.phase = .starting keys i)
    (input : Input)
    (hinput : input = .fatal ∨ input = .clockError ∨ (∃ t, input = .startTime t) ∨ (∃ t, input = .prepareFailed t)) :
    (∀ k' j', (Spec.Gate.step s input).phase ≠ .starting k' j') ∧
    (Spec.Gate.step s input).pending.size ≤ s.pending.size ∧
    (¬ Contracts.Wire.Receiving (Spec.Gate.step s input).phase) := by
  have drain_nonrec (fuel : Nat) (x : Session)
      (hphase : (match x.phase with
        | .truncating | .forking .. | .waitingToReply .. => True | _ => False)) :
      (sessionFn% drain) fuel x = x := by
    cases fuel with
    | zero => rfl
    | succ fuel =>
      rw [sessionFn% drain.eq_def]
      simp only [Id.run]
      cases hp : x.phase <;> rw [hp] at hphase <;> try exact hphase.elim
      all_goals rfl
  have pause_shape (x : Session) :
      (match ((sessionFn% pause) x).phase with | .truncating | .forking .. | .waitingToReply .. => True | _ => False) ∧
      ((sessionFn% pause) x).pending.size ≤ x.pending.size := by
    rw [sessionFn% pause.eq_def]
    exact ⟨trivial, Nat.zero_le _⟩
  have adv_shape :
      let x := (sessionFn% advance) s input
      (match x.phase with | .truncating | .forking .. | .waitingToReply .. => True | _ => False) ∧
      x.pending.size ≤ s.pending.size := by
    rcases hinput with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
    · rw [sessionFn% advance.eq_def, phase]; exact pause_shape s
    · rw [sessionFn% advance.eq_def, phase]; exact pause_shape s
    · rw [sessionFn% advance.eq_def, phase]
      dsimp only
      cases requestDeadlines t s.lifetimeMs with
      | none => exact pause_shape s
      | some p => exact ⟨trivial, Nat.le_refl _⟩
    · rw [sessionFn% advance.eq_def, phase]
      dsimp only
      cases requestDeadlines t s.lifetimeMs with
      | none => exact pause_shape s
      | some p =>
        dsimp only
        rw [sessionFn% noChild.eq_def, sessionFn% sealBeforeSleep.eq_def]
        cases sealRep keys i (frameOf (parentFailurePlan p.2).ending (parentFailurePlan p.2).out) with
        | none => exact pause_shape _
        | some f => exact ⟨trivial, Nat.le_refl _⟩
  obtain ⟨hshape, hpend⟩ := adv_shape
  have eqStep : Spec.Gate.step s input = (sessionFn% advance) s input :=
    drain_nonrec _ _ hshape
  rw [eqStep]
  refine ⟨?_, hpend, ?_⟩
  · intro k' j' eq
    rw [eq] at hshape; exact hshape
  · intro rec
    generalize hph : ((sessionFn% advance) s input).phase = ph at hshape rec
    cases rec <;> simp at hshape

private theorem observe_clock_eq {a : Monitor} {e : Edge} {args : Syscalls.RawArguments} {v : Int}
    {keys i q}
    (evEmpty : e.events = [])
    (ns : installed.nsm.observe e = ([], []))
    (cObs : e.call = some ⟨pid1, 228, args, some v⟩)
    (phase : a.session.phase = .starting keys i)
    (active : a.active = some i)
    (attemptAt : a.attempts[i]? = some q) :
    observe installed a e = (obsFn% requestStep) a q e ⟨pid1, 228, args, some v⟩ v := by
  unfold observe
  rw [evEmpty, List.filterMap_nil, ns]
  dsimp only [Id.run, pure, bind]
  rw [List.forIn_nil, List.forIn_nil, cObs]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false,
    List.forIn_nil,
    show ((228 : Nat) == 57) = false from rfl, show ((228 : Nat) == 293) = false from rfl,
    show ((228 : Nat) == 61) = false from rfl, show ((228 : Nat) == 62) = false from rfl,
    show ((228 : Nat) == 1) = false from rfl, show ((228 : Nat) == 34) = false from rfl,
    show ((228 : Nat) == 2) = false from rfl, show ((228 : Nat) == 0) = false from rfl,
    show ((228 : Nat) == 230) = false from rfl,
    show ((228 : Nat) == 318) = false from rfl, Bool.false_or, Bool.false_and]
  dsimp only [pure]
  simp only [phase, active, attemptAt, ite_self]

private theorem clock_observe_eq {h s w u} {answers : List Answer}
    (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    {v : BitVec 64} {keys i q}
    (eCall : (Edge.mk s (.reply answers) u []).call =
      some ⟨pid1, 228, Engine.syscallArguments call.entry.context, some v.toInt⟩)
    (arg1 : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (nsmEq : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (active : (monAt installed h).active = some i)
    (attemptAt : (monAt installed h).attempts[i]? = some q)
    (ready : q.setupFailed = false → q.pipes.size = 3 ∧ q.inputClosed = true) :
    let e := Edge.mk s (.reply answers) u []
    let a := monAt installed h
    let a' := monAt installed (h ++ [e])
    a'.valid = true ∧
    a'.active = some i ∧
    a'.truncateAttempted = a.truncateAttempted ∧
    a'.session.pending.size ≤ a.session.pending.size ∧
    ¬ Contracts.Wire.Receiving a'.session.phase ∧
    ((timespec u (Engine.syscallArguments call.entry.context).arg2 = none ∧
      a'.session = Spec.Gate.step a.session .fatal ∧ a'.attempts = a.attempts) ∨
     (∃ t, timespec u (Engine.syscallArguments call.entry.context).arg2 = some t ∧
      ((v.toInt ≠ 0 ∧ a'.session = Spec.Gate.step a.session .clockError ∧ a'.attempts = a.attempts) ∨
       (v.toInt = 0 ∧
        a'.session = Spec.Gate.step a.session (if q.setupFailed then .prepareFailed t else .startTime t) ∧
        a'.attempts = a.attempts.modify i (fun x => {x with t := some t, parentFailed := x.setupFailed}))))) := by
  let e := Edge.mk s (.reply answers) u []
  let a := monAt installed h
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) nsmEq
  have stepMon : monAt installed (h ++ [e]) = {observe installed a e with pos := a.pos + 1} := by
    simp [monAt, monitor, List.foldl_append, a]
  have obsEq : observe installed a e =
      (obsFn% requestStep) a q e
        ⟨pid1, 228, Engine.syscallArguments call.entry.context, some v.toInt⟩ v.toInt :=
    observe_clock_eq rfl ns eCall phase active attemptAt
  have valid0 : a.valid = true := inv.endpoint.monitor
  have checkOk : (!q.setupFailed && (q.pipes.size != 3 || !q.inputClosed)) = false := by
    cases hsf : q.setupFailed with
    | true => rfl
    | false =>
      obtain ⟨hsz, hcl⟩ := ready hsf
      simp [hsz, hcl]
  have reqEq :
      (obsFn% requestStep) a q e
        ⟨pid1, 228, Engine.syscallArguments call.entry.context, some v.toInt⟩ v.toInt =
      match timespec u (Engine.syscallArguments call.entry.context).arg2 with
      | none => (obsFn% feed) a .fatal
      | some t =>
        if v.toInt != 0 then (obsFn% feed) a .clockError
        else
          let b := {a with attempts := a.attempts.modify i fun x => {x with t := some t, parentFailed := x.setupFailed}}
          (obsFn% feed) b (if q.setupFailed then .prepareFailed t else .startTime t) := by
    rw [obsFn% requestStep.eq_def]
    simp only [Id.run, pure, a, phase, checkOk, Bool.false_eq_true, ite_false, arg1,
      bne_self_eq_false, Bool.or_false, obsFn% modifyAttempt.eq_def, active]
    cases timespec u (Engine.syscallArguments call.entry.context).arg2 with
    | none => rfl
    | some t => rfl
  dsimp only
  rw [stepMon, obsEq, reqEq]
  cases hts : timespec u (Engine.syscallArguments call.entry.context).arg2 with
  | none =>
    obtain ⟨notStart, pendLe, notRec⟩ := step_starting_not_starting a.session keys i phase .fatal (.inl rfl)
    rw [feed_starting_fields phase notStart]
    exact ⟨valid0, active, rfl, pendLe, notRec, .inl ⟨rfl, rfl, rfl⟩⟩
  | some t =>
    by_cases hzero : v.toInt = 0
    · have hneF : (v.toInt != 0) = false := by simp [hzero]
      simp only [hneF, Bool.false_eq_true, ite_false]
      let inp := if q.setupFailed then Input.prepareFailed t else .startTime t
      have hinp : inp = .fatal ∨ inp = .clockError ∨ (∃ t, inp = .startTime t) ∨ (∃ t, inp = .prepareFailed t) := by
        cases hsf : q.setupFailed <;> simp [inp, hsf]
      obtain ⟨notStart, pendLe, notRec⟩ := step_starting_not_starting a.session keys i phase inp hinp
      let b : Monitor := {a with attempts := a.attempts.modify i fun x => {x with t := some t, parentFailed := x.setupFailed}}
      have hbPhase : b.session.phase = .starting keys i := phase
      rw [feed_starting_fields hbPhase notStart]
      exact ⟨valid0, active, rfl, pendLe, notRec, .inr ⟨t, rfl, .inr ⟨hzero, rfl, rfl⟩⟩⟩
    · have hneT : (v.toInt != 0) = true := by simp [bne_iff_ne, hzero]
      simp only [hneT, ite_true]
      obtain ⟨notStart, pendLe, notRec⟩ := step_starting_not_starting a.session keys i phase .clockError (.inr (.inl rfl))
      rw [feed_starting_fields phase notStart]
      exact ⟨valid0, active, rfl, pendLe, notRec, .inr ⟨t, rfl, .inl ⟨hzero, rfl, rfl⟩⟩⟩

private theorem array_getElem?_modify {α : Type} (xs : Array α) (i j : Nat) (f : α → α) :
    (xs.modify i f)[j]? = if j = i then xs[i]?.map f else xs[j]? := by
  have hsz : (xs.modify i f).size = xs.size := Array.size_modify ..
  by_cases hj : j < xs.size
  · rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hj]
    by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_getElem hj, Option.map_some, Array.getElem_modify_self]
    · rw [ite_eq_right hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hji : j = i
    · subst j
      rw [ite_eq_left rfl, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ i),
        Array.getElem?_eq_none (by omega : xs.size ≤ i)]
      rfl
    · rw [ite_eq_right hji, Array.getElem?_eq_none (by omega : (xs.modify i f).size ≤ j),
        Array.getElem?_eq_none (by omega : xs.size ≤ j)]

@[reducible] private def cutBeforeClock {α : Type} (start permitted stop live : α → Bool) (xs : List α) :
    Option (List α) := do
  let before := xs.takeWhile start
  let rest := xs.drop before.length
  let z ← rest.head?
  guard (permitted z)
  let segment := rest.takeWhile stop
  let _ ← rest[segment.length]?
  guard (segment.all live)
  return before ++ segment

private theorem cutBeforeClock_append {α : Type} (start permitted stop live : α → Bool)
    (xs : List α) (e : α) (noStart : start e = true) (noStop : stop e = true) :
    cutBeforeClock start permitted stop live (xs ++ [e]) = cutBeforeClock start permitted stop live xs := by
  unfold cutBeforeClock
  rw [List.takeWhile_append]
  by_cases all : (xs.takeWhile start).length = xs.length
  · simp [all, noStart]
  · simp only [all, ite_false]
    let rest := xs.drop (xs.takeWhile start).length
    have inside : (xs.takeWhile start).length < xs.length :=
      Nat.lt_of_le_of_ne (List.takeWhile_sublist _).length_le all
    have after : (xs ++ [e]).drop (xs.takeWhile start).length = rest ++ [e] := by
      simp [rest, List.drop_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt inside)]
    rw [after]
    have ne : rest ≠ [] := by
      intro nil
      have len := congrArg List.length nil
      simp [rest] at len; omega
    have head : (rest ++ [e]).head? = rest.head? := by
      cases h : rest with
      | nil => exact (ne h).elim
      | cons _ _ => rfl
    change (do let z ← (rest ++ [e]).head?; guard (permitted z)
               let segment := (rest ++ [e]).takeWhile stop
               let _ ← (rest ++ [e])[segment.length]?
               guard (segment.all live); pure (xs.takeWhile start ++ segment)) =
           (do let z ← rest.head?; guard (permitted z)
               let segment := rest.takeWhile stop
               let _ ← rest[segment.length]?
               guard (segment.all live); pure (xs.takeWhile start ++ segment))
    rw [head]
    congr 1; funext z; congr 1; funext _
    rw [List.takeWhile_append]
    by_cases final : (rest.takeWhile stop).length = rest.length
    · simp [final, noStop]
    · have lt : (rest.takeWhile stop).length < rest.length :=
        Nat.lt_of_le_of_ne (List.takeWhile_sublist _).length_le final
      simp only [final, ite_false, List.getElem?_append_left lt]

/-- Transport `AttemptRefinement` across a `clock_gettime` (228) edge that updates active attempt `i`
with `t := some t, parentFailed := setupFailed` while `q.child = none`. -/
private theorem attempts_clock_update {h s w u} {answers : List Answer}
    (inv : Invariant installed h s w)
    {call : KernelData.PendingSyscall s.external pid1}
    {v : BitVec 64} {i q t}
    (eCall : (Edge.mk s (.reply answers) u []).call =
      some ⟨pid1, 228, Engine.syscallArguments call.entry.context, some v.toInt⟩)
    (attemptAt : (monAt installed h).attempts[i]? = some q)
    (noChild : q.child = none)
    (attEq : (monAt installed (h ++ [Edge.mk s (.reply answers) u []])).attempts =
      (monAt installed h).attempts.modify i (fun x => {x with t := some t, parentFailed := x.setupFailed}))
    (tasks : ∀ tid : Tid, 1 < tid.val → u.external.task? tid = s.external.task? tid)
    (procs : ∀ tid : Tid, 1 < tid.val →
      u.external.process? tid.toProcessId = s.external.process? tid.toProcessId) :
    AttemptRefinement installed (history (h ++ [Edge.mk s (.reply answers) u []])) := by
  let e := Edge.mk s (.reply answers) u []
  let a := history h
  let b := history (h ++ [e])
  have noFork : ∀ c, e.call = some c → c.tid = pid1 → c.nr ≠ 57 := by
    intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide
  have noRead : ∀ r sink, sinkRead? r sink e = none :=
    Successor.sinkRead_none_of_nr (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide)
  have noExec : ∀ tid : Tid, 1 < tid.val → executed e tid = false := by
    intro tid lo
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    simp [executed, e, call.selected, ne]
  have parent : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false := by
    intro tid lo
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    simp [childSelected, e, call.selected, ne]
  have win (x : Attempt) : attemptEdges b x = attemptEdges a x ∨ attemptEdges b x = attemptEdges a x ++ [e] := by
    unfold attemptEdges
    have edgesEq : b.edges = a.edges ++ [e] := rfl
    rw [edgesEq]
    have drop {ys : List Edge} : (ys ++ [e]).drop (x.beginAt + 1) = ys.drop (x.beginAt + 1) ∨
        (ys ++ [e]).drop (x.beginAt + 1) = ys.drop (x.beginAt + 1) ++ [e] := by
      rw [List.drop_append]
      cases (x.beginAt + 1) - ys.length <;> simp
    cases hf : x.finishAt with
    | none => simpa [List.take_of_length_le] using drop (ys := a.edges)
    | some n =>
      by_cases done : n + 1 ≤ a.edges.length
      · left; simp [List.take_append_of_le_length done]
      · have over := Nat.le_of_not_ge done
        have ext : (a.edges ++ [e]).length ≤ n + 1 := by simp; omega
        simpa [List.take_of_length_le over, List.take_of_length_le ext] using drop (ys := a.edges)
  have getMod (j : Nat) :
      ((monAt installed h).attempts.modify i (fun x => {x with t := some t, parentFailed := x.setupFailed}))[j]? =
        if j = i then some {q with t := some t, parentFailed := q.setupFailed}
        else (monAt installed h).attempts[j]? := by
    rw [array_getElem?_modify, attemptAt]
    rfl
  have cutQuiet (es : List Edge) (tid : Tid) (lo : 1 < tid.val) :
      deadlinePrefix tid (es ++ [e]) = deadlinePrefix tid es := by
    unfold deadlinePrefix
    apply cutBeforeClock_append (xs := es) (e := e)
    · change (!e.call.any _) = true
      rw [eCall]; simp
    · let killed (st : ExitStatus) := match st with
        | .killed sig _ => sig == Signal.SIGKILL
        | _ => false
      change (!(((s.external.task? tid).any (fun x => x.exitWork.isNone) &&
        (s.external.process? tid.toProcessId).any (fun p => p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone)) &&
        (((u.external.process? tid.toProcessId).any (fun p => p.groupExit.any killed || p.exitStatus.any killed) ||
          (u.external.task? tid).any (fun x => x.exitWork.any (fun y => killed y.status))) ||
          (([] : List Event).filterMap _).any killed))) = true
      rw [tasks tid lo, procs tid lo]
      cases ht : s.external.task? tid with
      | none => rfl
      | some task =>
        cases hp : s.external.process? tid.toProcessId with
        | none => simp
        | some proc =>
          cases h1 : task.exitWork <;> cases h2 : proc.groupExit <;> cases h3 : proc.exitStatus <;> cases h4 : proc.leaderExitStatus <;>
            simp [h1, h2, h3, h4]
  have quietModel : ∀ (j : Nat) (x : Attempt), (monAt installed h).attempts[j]? = some x →
      (∀ sink, x.pipes[1]? = some sink → ∃ reader, OutputReader b x sink reader) ∧
      (∀ run, childProjection b x = some run → ∃ reader, AttemptDrain b x run reader) ∧
      (x.drained = true → ∀ run, childProjection b x = some run →
        ∃ reader, OutputReader b x run.sink reader ∧
          ∀ z, beforeChild b x run.tid z → z.actor = some pid1 → BeforeWait z run.sink reader) ∧
      AttemptProcesses (attemptEdges b x) x := by
    intro j x hx
    have src := inv.endpoint.refined.attempts
    have readerExt {x' sink r} (old : OutputReader a x' sink r) : OutputReader b x' sink r := by
      obtain ⟨z, mem, c, bytes, rest⟩ := old.birth
      rcases win x' with stable | more
      · exact ⟨z, stable ▸ mem, c, bytes, rest⟩
      · exact ⟨z, more ▸ List.mem_append_left _ mem, c, bytes, rest⟩
    have procExt {x'} (prior : AttemptProcesses (attemptEdges a x') x') :
        AttemptProcesses (attemptEdges b x') x' := by
      rcases win x' with stable | more
      · exact stable ▸ prior
      · rw [more]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro tid f; obtain ⟨lo, hi, z, mem, rest⟩ := prior.child tid f
          exact ⟨lo, hi, z, List.mem_append_left _ mem, rest⟩
        · intro fail; obtain ⟨zero, old⟩ := prior.prepareFailed fail
          refine ⟨zero, fun z mem c call => ?_⟩
          rcases List.mem_append.mp mem with keep | last
          · exact old z keep c call
          · obtain rfl := List.mem_singleton.mp last; exact noFork c call
        · intro fail setup; obtain ⟨zero, z, mem, rest⟩ := prior.forkFailed fail setup
          exact ⟨zero, z, List.mem_append_left _ mem, rest⟩
        · intro n kill; obtain ⟨tid, k, z, mem, rest⟩ := prior.kill n kill
          exact ⟨tid, k, z, List.mem_append_left _ mem, rest⟩
    have projExt (tid : Tid) (hc : x.child = some tid) (more : attemptEdges b x = attemptEdges a x ++ [e]) :
        childProjection b x = childProjection a x ∧
        (∀ run, childProjection b x = some run → run.tid = tid) ∧
        (∀ z, beforeChild b x tid z → beforeChild a x tid z) := by
      have lo : 1 < tid.val := ((src.processes j x hx).child tid hc).1
      have kEq : deadlinePrefix tid (attemptEdges b x) = deadlinePrefix tid (attemptEdges a x) :=
        more ▸ cutQuiet (attemptEdges a x) tid lo
      let es := attemptEdges a x
      let cut := deadlinePrefix tid es
      have split : ((cut.getD (attemptEdges b x)).dropWhile (fun y => !executed y tid)) =
          ((cut.getD es).dropWhile (fun y => !executed y tid)) ∨
          ∃ y ys, ((cut.getD es).dropWhile (fun y => !executed y tid)) = y :: ys ∧
            ((cut.getD (attemptEdges b x)).dropWhile (fun y => !executed y tid)) = y :: (ys ++ [e]) := by
        cases hcut : cut with
        | some part => left; rfl
        | none =>
          rw [more, Option.getD_none, Option.getD_none, List.dropWhile_append]
          cases hd : es.dropWhile (fun y => !executed y tid) with
          | nil => left; simp [noExec tid lo]
          | cons y ys => right; exact ⟨y, ys, rfl, rfl⟩
      have proj : childProjection b x = childProjection a x := by
        unfold childProjection
        rw [hc]
        cases x.pipes[0]? with
        | none => rfl
        | some s0 =>
          cases x.pipes[1]? with
          | none => rfl
          | some s1 =>
            simp only [Option.bind_eq_bind, Option.bind_some]
            rw [kEq]
            rcases split with same | ⟨y, ys, old, new⟩
            · rw [same]
            · have notEdge : (privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge) tid e = false := by
                change (s.external.current == some tid ||
                  (s.external.current.isNone && s.external.notifyingChild == some tid.toProcessId)) = false
                have ne : pid1 ≠ tid := by rintro rfl; contradiction
                simp [call.selected, ne]
              rw [old, new]; simp [List.filter_append, notEdge]
      refine ⟨proj, ?_, ?_⟩
      · intro run pr
        unfold childProjection at pr
        rw [hc] at pr
        cases hs0 : x.pipes[0]? with
        | none => simp [hs0] at pr
        | some s0 =>
          cases hs1 : x.pipes[1]? with
          | none => simp [hs0, hs1] at pr
          | some s1 =>
            simp only [hs0, hs1, Option.bind_eq_bind, Option.bind_some] at pr
            cases hdw : ((deadlinePrefix tid (attemptEdges b x)).getD (attemptEdges b x)).dropWhile (fun y => !executed y tid) with
            | nil =>
              rw [hdw] at pr
              cases hc2 : deadlinePrefix tid (attemptEdges b x) <;> simp [hc2, guard, failure, Alternative.failure] at pr
              cases pr; rfl
            | cons _ _ => rw [hdw] at pr; simp at pr; cases pr; rfl
      · intro z hit
        unfold beforeChild at hit ⊢
        dsimp only at hit ⊢
        rw [kEq] at hit
        rcases split with same | ⟨y, ys, old, new⟩
        · rw [same] at hit; exact hit
        · rw [new] at hit; rw [old]
          simp only [List.drop_succ_cons, List.drop_zero] at hit ⊢
          obtain ⟨pre, mid, next, post, eqSplit, own, later⟩ := hit
          rcases List.eq_nil_or_concat post with rfl | ⟨rest, last, rfl⟩
          · have decomp : ys ++ [e] = (pre ++ z :: mid) ++ [next] := by simpa using eqSplit
            cases (List.append_singleton_inj.mp decomp).2
            simp [parent tid lo] at later
          · have decomp : ys ++ [e] = (pre ++ z :: (mid ++ next :: rest)) ++ [last] := by
              simpa [List.concat_eq_append] using eqSplit
            exact ⟨pre, mid, next, rest, (List.append_singleton_inj.mp decomp).1, own, later⟩
    refine ⟨fun sink hs => ?_, fun run pr => ?_, fun dr run pr => ?_, procExt (src.processes j x hx)⟩
    · obtain ⟨r, orig⟩ := src.reader j x hx sink hs
      exact ⟨r, readerExt orig⟩
    · rcases win x with stable | more
      · obtain ⟨r, d⟩ := src.drain j x hx run (by simpa [childProjection, stable] using pr)
        exact ⟨r, ⟨by simpa only [stable] using d.origin.birth⟩,
          by simpa only [stable] using d.resumedRead, by simpa only [drainReads, stable] using d.readsAfterWait,
          by simpa only [drainReads, stable] using d.chain, by simpa only [drainReads, stable] using d.output,
          by simpa only [drainReads, stable] using d.eof⟩
      · cases hc : x.child with
        | none => simp [childProjection, hc] at pr
        | some tid =>
          obtain ⟨proj, _, _⟩ := projExt tid hc more
          obtain ⟨r, d⟩ := src.drain j x hx run (proj ▸ pr)
          have readsEq : drainReads b x r run.sink = drainReads a x r run.sink := by
            simp [drainReads, more, List.zipIdx_append, List.filterMap_append, noRead]
          have chainExt : ∀ {es init reads}, ReadChain es run.sink init reads → ReadChain (es ++ [e]) run.sink init reads := by
            intro es init reads ch
            induction ch with
            | nil => exact .nil _
            | read pos bf af con eof _ ih =>
              exact .read (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]; exact pos) bf af con eof ih
          refine ⟨r, readerExt d.origin, ?_, ?_, ?_, by simpa only [readsEq] using d.output,
            by simpa only [readsEq] using d.eof⟩
          · intro z mem ans bs res read
            rw [more] at mem
            rcases List.mem_append.mp mem with past | last
            · exact d.resumedRead z past ans bs res read
            · obtain rfl := List.mem_singleton.mp last; rw [noRead] at read; contradiction
          · intro idx chunk mem
            obtain ⟨k, lt, z, c, pos, rest⟩ := d.readsAfterWait idx chunk (readsEq ▸ mem)
            exact ⟨k, lt, z, c, more ▸ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose]; exact pos), rest⟩
          · rw [more, readsEq]; exact chainExt d.chain
    · rcases win x with stable | more
      · obtain ⟨r, orig, turns⟩ := src.beforeWaitDrained j x hx dr run (by simpa [childProjection, stable] using pr)
        exact ⟨r, ⟨by simpa only [stable] using orig.birth⟩, by simpa only [beforeChild, stable] using turns⟩
      · cases hc : x.child with
        | none => simp [childProjection, hc] at pr
        | some tid =>
          obtain ⟨proj, runTid, past⟩ := projExt tid hc more
          obtain ⟨r, orig, turns⟩ := src.beforeWaitDrained j x hx dr run (proj ▸ pr)
          refine ⟨r, readerExt orig, fun z mem act => ?_⟩
          rw [runTid run pr] at mem
          exact turns z ((runTid run pr).symm ▸ past z mem) act
  constructor
  · intro j x pos sink atSink
    change (monAt installed (h ++ [e])).attempts[j]? = some x at pos
    rw [attEq, getMod] at pos
    split at pos
    · cases pos
      obtain ⟨r, orig⟩ := (quietModel i q attemptAt).1 sink atSink
      exact ⟨r, ⟨orig.birth⟩⟩
    · exact (quietModel j x pos).1 sink atSink
  · intro j x pos run pr
    change (monAt installed (h ++ [e])).attempts[j]? = some x at pos
    rw [attEq, getMod] at pos
    split at pos
    · cases pos
      simp [childProjection, noChild] at pr
    · exact (quietModel j x pos).2.1 run pr
  · intro j x pos dr run pr
    change (monAt installed (h ++ [e])).attempts[j]? = some x at pos
    rw [attEq, getMod] at pos
    split at pos
    · cases pos
      simp [childProjection, noChild] at pr
    · exact (quietModel j x pos).2.2.1 dr run pr
  · intro j x pos
    change (monAt installed (h ++ [e])).attempts[j]? = some x at pos
    rw [attEq, getMod] at pos
    split at pos
    · cases pos
      have prior := (quietModel i q attemptAt).2.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro tid hc; simp [noChild] at hc
      · intro sf; exact prior.prepareFailed sf
      · intro pf sf; dsimp only at pf sf; rw [sf] at pf; cases pf
      · intro n hk; exact prior.kill n hk
    · exact (quietModel j x pos).2.2.2

/-! ## `DeadlinesClockCut` and `clock_reply_post` -/

/-- State of PID 1 when its pending `clock_gettime(CLOCK_MONOTONIC, phaseSP + 0x1e0)` syscall is
ready to accept a kernel `.reply` at the `.deadlines` site. -/
structure DeadlinesClockCut (h : List Edge) (s : KernelState)
    (call : KernelData.PendingSyscall s.external pid1)
    (keys : Keys) (attemptIdx : Nat) (attempt : Attempt) : Prop where
  pending : s.external.pendingSyscall? pid1 = some call
  nr : Engine.syscallNumber call.entry.context = 228
  arg1 : (Engine.syscallArguments call.entry.context).arg1 = 1
  arg2 : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0
  rip : call.entry.returnPoint.rip = 0x40032a
  rsp : (call.entry.context.get .rsp).toNat = Control.phaseSP - 8
  retAddr : (memLoad s.external (BitVec.ofNat 64 (Control.phaseSP - 8)) 64).toNat < LinuxUserProofs.Memory.userLimit
  noNotify : call.task.rseqNotify = false
  setup : VM.SyscallSetup s
  ready : ∀ v k, ReadyToStepAt 0 true (VM.returned s call.entry v k)
  phase : (monAt installed h).session.phase = .starting keys attemptIdx
  active : (monAt installed h).active = some attemptIdx
  attemptAt : (monAt installed h).attempts[attemptIdx]? = some attempt
  pipesReady : attempt.setupFailed = false → attempt.pipes.size = 3 ∧ attempt.inputClosed = true
  noChild : attempt.child = none
  noReply : attempt.emittedReply = none
  notTruncated : (monAt installed h).truncateAttempted = false
  notPaused : ∀ z ∈ h, ¬ Control.AtPause z.before

/-- Full one-edge successor `Effect`, `SitePolicy .deadlines`, and NSM silence for the
`clock_gettime(CLOCK_MONOTONIC, phaseSP + 0x1e0)` reply at `.deadlines`. -/
theorem clock_reply_post {h s w u es answers call keys attemptIdx attempt}
    (inv : Invariant installed h s w) (site : siteAt h s = .deadlines)
    (cut : DeadlinesClockCut h s call keys attemptIdx attempt)
    (step : Engine.step P s (.reply answers) = .next u es) :
    GatePost .deadlines h s w (.reply answers) := by
  unfold GatePost
  rw [step]
  obtain ⟨space, v, t', bytes, b', vm, hv, lenLe, stored, uEq, rfl, eCall⟩ :=
    clock_reply_dispatch inv cut.pending cut.nr cut.arg1 cut.arg2 cut.noNotify step
  let e : Edge := ⟨s, .reply answers, u, []⟩
  let k' : KernelData := {s.external with time := t', backing := b'}
  have hExt : u.external = k'.setTask pid1 {call.task with phase := .user} := by
    rw [uEq]; rfl
  have oldTask : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have newTask : u.external.task? pid1 = some {call.task with phase := .user} := by
    rw [hExt, task?_setTask]; simp
  have uCur : u.external.current = some pid1 := by rw [hExt]; exact call.selected
  have uUser : Control.selected u := ⟨uCur, by simp [newTask, Task.Phase.isUser]⟩
  have uRip : u.RIP = 0x40032a := by
    rw [uEq]
    change (call.entry.complete v).RIP = 0x40032a
    exact cut.rip
  have uRsp : (u.regValue .rsp).toNat = Control.phaseSP - 8 := by
    rw [uEq]
    change ((call.entry.complete v).get .rsp).toNat = _
    have eq : (call.entry.complete v).get .rsp = call.entry.context.get .rsp := by
      simp only [SyscallEntry.complete, Machine.ThreadContext.get, Machine.ThreadContext.set]
      rw [Vector.getElem_set_ne]
      decide
    rw [eq]; exact cut.rsp
  have uSpaces : u.external.spaces = s.external.spaces := by rw [hExt]; rfl
  have uSpace0 : u.external.space? ⟨0⟩ = some space := by
    simpa only [KernelData.space?, uSpaces] using vm
  have uFiles : u.external.fileSystem = s.external.fileSystem := by rw [hExt]; rfl
  have uProcs : u.external.processes = s.external.processes := by rw [hExt]; rfl
  have uNsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by rw [hExt]; rfl
  have uTty : u.external.ttys = s.external.ttys := by rw [hExt]; rfl
  have uFtables : u.external.fileTables = s.external.fileTables := by rw [hExt]; rfl
  have uOpenFiles : u.external.openFiles = s.external.openFiles := by rw [hExt]; rfl
  have uKvm : u.external.drivers.kvm = s.external.drivers.kvm := by rw [hExt]; rfl
  have uBacking : u.external.backing = b' := by rw [hExt]; rfl
  have nextPageEq : b'.nextPage = s.external.backing.nextPage := VM.writeBytes_nextPage stored
  have sep := inv.endpoint.refined.machine.separateBacking space vm
  have taskSp : call.task.space = ⟨0⟩ :=
    inv.endpoint.refined.machine.images.taskSpace call.task oldTask
  have awayFrame {x : Nat} (away : ∀ j < bytes.length, x ≠ 0x447bb0 + j) :=
    writeBytes_frame_addr sep stored away
  -- Inode bytes preserved via `PrivateWrites`
  have inodeBytes : ∀ p ∈ s.external.fileSystem.pages,
      ∀ off < BackingStore.pageSize, u.external.backing.read p off = s.external.backing.read p off := by
    intro p hp off hoff
    rw [uBacking]
    unfold AddressSpace.writeBytes at stored
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at stored
    obtain ⟨_, _, rfl⟩ := stored
    obtain ⟨sp0, m0, bp0, vm0, page0, back0, w0, _, _, _⟩ := clock_buf_bss inv
    cases Option.some.inj (vm0.symm.trans vm)
    have hdisj : bp0 ≠ p := fun eq =>
      inv.endpoint.refined.machine.privateWrites.disjoint space vm 0x447bb0 m0 bp0 page0 w0 back0 (eq ▸ hp)
    change (bytes.zipIdx.foldl (fun b pair => space.writeByte b (0x447bb0 + pair.2) pair.1) s.external.backing).read p off = _
    apply List.foldlRecOn (motive := fun b : BackingStore => b.read p off = s.external.backing.read p off)
      bytes.zipIdx (fun b pair => space.writeByte b (0x447bb0 + pair.2) pair.1) rfl
    rintro prev eq ⟨val, j⟩ mem
    have lt : j < bytes.length := (List.mem_zipIdx' mem).1
    have samePage : (0x447bb0 + j) / BackingStore.pageSize = 0x447bb0 / BackingStore.pageSize := by
      simp only [BackingStore.pageSize]; omega
    have mapJ : space.mappingAt? (0x447bb0 + j) = some m0 := by
      unfold AddressSpace.mappingAt? at page0 ⊢; rw [samePage]; exact page0
    have nePair : (bp0, (0x447bb0 + j) % BackingStore.pageSize) ≠ (p, off) := by
      intro same; exact hdisj (Prod.mk.inj same).1
    simp only [AddressSpace.writeByte, AddressSpace.resolve, mapJ, back0, Option.bind_some, Option.map_some]
    rw [LinuxUserProofs.Memory.read_write prev bp0 ((0x447bb0 + j) % BackingStore.pageSize) p off val
      (Nat.mod_lt _ (by decide)) hoff]
    simp [nePair, eq]
  -- 1. EdgeFacts
  have nonempty : h ≠ [] := nonempty_at_deadlines inv site
  have shape : ModelFileShape s.external.fileSystem := by
    cases inv.reached with
    | boot _ _ => exact (nonempty rfl).elim
    | @snoc _ before d _ es _ _ => exact shape_after (inv.edges ⟨before, d, s, es⟩ (by simp)).files
  have fsUnch : FileSystemUnchanged s u := ⟨uFiles, inodeBytes⟩
  have uTaskOther : ∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid := by
    intro tid ne
    rw [hExt, task?_setTask, ite_eq_right (Ne.symm ne)]
    rfl
  have socketsAfter : EngineSocketFree u := by
    intro tid task sp ht hsp hexec fd f hfd
    have hsp' : s.external.space? task.space = some sp := by
      simpa only [KernelData.space?, uSpaces] using hsp
    by_cases hpid : tid = pid1
    · subst tid
      rw [newTask] at ht; cases ht
      have hfd' : descriptorFile? s pid1 fd = some f := by
        unfold descriptorFile? KernelData.fileTable? at hfd ⊢
        simp only [newTask, oldTask, uFtables, uOpenFiles] at hfd ⊢
        exact hfd
      exact inv.endpoint.sockets pid1 call.task sp oldTask hsp' hexec fd f hfd'
    · have ht' : s.external.task? tid = some task := (uTaskOther tid hpid).symm.trans ht
      have hfd' : descriptorFile? s tid fd = some f := by
        unfold descriptorFile? KernelData.fileTable? at hfd ⊢
        simp only [ht, ht', uFtables, uOpenFiles] at hfd ⊢
        exact hfd
      exact inv.endpoint.sockets tid task sp ht' hsp' hexec fd f hfd'
  have edgeFacts : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape fsUnch, inv.endpoint.sockets, socketsAfter, ?_, ?_, ?_⟩
    · intro id
      change ttyWritten s u id = []
      unfold ttyWritten KernelData.tty?
      rw [uTty]
      cases s.external.ttys.get? id <;> simp
    · intro c hc
      rw [eCall] at hc; cases hc
      refine ⟨by dsimp only; simp only [ite_true]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> first | exact absurd h (by dsimp only; decide) | exact absurd h.1 (by dsimp only; decide) |
          exact absurd h.2 (by dsimp only; decide) | (rcases h with h | h <;> exact absurd h (by dsimp only; decide))
    · intro tid hex
      by_cases hpid : tid = pid1
      · subst tid
        have oldPh : call.task.phase = .syscall call.entry := pending_phase call
        have neExec : (call.task.phase == Task.Phase.exec) = false := by rw [oldPh]; rfl
        have ne59 : Engine.syscallNumber call.entry.context ≠ 59#64 := by rw [cut.nr]; decide
        simp [executed, e, call.selected, oldTask, neExec, cut.pending, ne59] at hex
      · simp [executed, e, call.selected, Ne.symm hpid] at hex
  -- 2. Monitor, channels, NSM, wire plan
  have ns : installed.nsm.observe e = ([], []) := nsm_silent (e := e) uNsm
  have ops : vsockOut installed.vsock (history (h ++ [e])) = vsockOut installed.vsock (history h) := by
    simp [vsockOut, e]
  have raw : rawAt installed (h ++ [e]) = rawAt installed h := congrArg (fun o => (channels o).session) ops
  have frames : framesAt installed (h ++ [e]) = framesAt installed h := congrArg records raw
  have plan : planned installed (h ++ [e]) w = planned installed h w := by simp only [planned, frames]
  have rxEq : rxAt installed (h ++ [e]) = rxAt installed h := by
    simp [rxAt, received, List.filterMap_append, List.flatMap_append, e, eCall, Edge.actor, call.selected,
      ns, guard, bind, Option.bind, failure, Alternative.failure]
  have sources : SameSources (rxAt installed h) (rxAt installed (h ++ [e])) := by
    rw [rxEq]; exact ⟨rfl, rfl, rfl⟩
  have sockHist : socketHistory installed (history (h ++ [e])) = socketHistory installed (history h) := by
    simp [socketHistory, List.foldl_append, e, eCall, Id.run] <;> rfl
  have channelsOk : ChannelFacts installed (h ++ [e]) := by
    obtain ⟨count, valid, ch, conn, hb, echo⟩ := inv.endpoint.channels
    refine ⟨by simpa [List.filter_append, e, eCall] using count, sockHist ▸ valid,
      ops ▸ ch, ops ▸ conn, ops ▸ hb, ops ▸ echo⟩
  obtain ⟨monValid, monActive, monTrunc, monPendLe, monNotRec, monCases⟩ :=
    clock_observe_eq inv eCall cut.arg1 uNsm cut.phase cut.active cut.attemptAt cut.pipesReady
  -- 3. MachineCuts
  have uRipNat : u.RIP.toNat = 0x40032a := by rw [uRip]; rfl
  have uNotRecord : ¬ AtRecord u := fun h => by
    unfold AtRecord at h
    rw [uRip] at h
    exact (by decide : (0x40032a : BitVec 64) ≠ BitVec.ofNat 64 ReleasePC.readFrame) h.2.2
  have uLowClear : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte u a = none := by
    intro a lo hi
    have old := inv.endpoint.memory.lowPagesClear a lo hi
    have away : ∀ j < bytes.length, a ≠ 0x447bb0 + j := fun j _ => by omega
    have readEq := (awayFrame away).1
    unfold Control.gateByte at old ⊢
    simp only [newTask, oldTask, taskSp, uSpace0, vm, uBacking, readEq,
      Option.bind_eq_bind, Option.bind_some] at old ⊢
    exact old
  have sendPending : SendPendingCut installed (h ++ [e]) := by
    intro _
    have oldPend : (monAt installed h).session.pending.size < 8 :=
      inv.endpoint.memory.sendPending (by rw [cut.phase]; intro r; cases r)
    exact Nat.lt_of_le_of_lt monPendLe oldPend
  have cuts : MachineCuts installed (h ++ [e]) u w := by
    refine ⟨fun hr => (uNotRecord hr).elim,
      fun _ h => by rw [uRipNat] at h; simp [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] at h,
      fun _ h => by rw [uRipNat] at h; simp [ReleasePC.frameWrites] at h,
      fun _ h => by rw [uRipNat] at h; simp [ReleasePC.pause] at h,
      ?_, CreateOpenCut.away (by rw [uRip]; decide), sendPending, uLowClear⟩
    rintro (⟨ctx, found, loc⟩ | ⟨t, ent, ht, hph, _⟩)
    · have cap := Control.activeContext uUser.1 uUser.2
      cases Option.some.inj (cap.symm.trans found)
      change u.RIP.toNat ∈ _ at loc
      rw [uRipNat] at loc; simp [ReleasePC.pauseLoop] at loc
    · rw [newTask] at ht; cases ht; simp [Task.Phase.syscallEntry?] at hph
  -- 4. OverflowCleanup & no prior overflow
  have noPriorOverflow : ¬ OverflowSeen h := by
    intro seen
    have ph := (inv.endpoint.overflow seen).1
    rw [cut.phase] at ph
    exact ph
  have overflowOk : OverflowCleanup installed (h ++ [e]) u := by
    rintro ⟨first, mem, bad⟩
    rcases List.mem_append.mp mem with old | last
    · exact (noPriorOverflow ⟨first, old, bad⟩).elim
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨c, t, seen, _, _, _, res0, tsSome, overAt⟩ := bad
      rw [eCall] at seen; cases seen
      have vZero : v.toInt = 0 := Option.some.inj res0
      rcases monCases with ⟨tsNone, _, _⟩ | ⟨t', tsEq, ⟨ne0, _, _⟩ | ⟨_, sessEq, attEq⟩⟩
      · rw [tsNone] at tsSome; cases tsSome
      · exact (ne0 vZero).elim
      · obtain rfl := Option.some.inj (tsSome.symm.trans tsEq)
        have life := monAt_lifetimeMs installed h
        have overNone : requestDeadlines t (monAt installed h).session.lifetimeMs = none := by
          rw [life]; exact (requestDeadlines_overflow t).mpr overAt
        have truncSess := overflow_before_fork (monAt installed h).session keys attemptIdx t
          cut.phase overNone (if attempt.setupFailed then .prepareFailed t else .startTime t)
          (by cases attempt.setupFailed <;> simp)
        refine ⟨?_, ?_, ?_⟩
        · rw [sessEq, truncSess]; trivial
        · refine ⟨attemptIdx, {attempt with t := some t, parentFailed := attempt.setupFailed}, t,
            monActive, ?_, rfl, overAt, cut.noChild, cut.noReply⟩
          rw [attEq, array_getElem?_modify, ite_eq_left rfl, cut.attemptAt]; rfl
        · rintro (⟨_, atOpen⟩ | tried)
          · rw [uRipNat] at atOpen; simp [ReleasePC.cleanup, ReleasePC.truncateOpens] at atOpen
          · have ht : (monAt installed (h ++ [e])).truncateAttempted = false := monTrunc.trans cut.notTruncated
            rw [ht] at tried
            exact Bool.noConfusion tried
  -- 5. WireRefinement (all fields vacuous at 0x40032a / .deadlines)
  have uEnter : enterSite u = none := by
    simp only [enterSite, uUser.1, uUser.2, uRip]; rfl
  have uSite : siteAt (h ++ [e]) u = .deadlines := by
    change (enterSite u).getD _ = _
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (enterSite u).getD (siteAt h s) = _
    rw [uEnter, site]; rfl
  have wireRef : WireRefinement installed (h ++ [e]) u w := by
    refine ⟨fun b _ atPC => by rw [uRipNat] at atPC; cases b <;> simp [ReleasePC.headerLoop, ReleasePC.headerRead, ReleasePC.bodyLoop, ReleasePC.bodyRead] at atPC,
      fun _ _ _ _ atRead => by rw [uSite] at atRead; contradiction,
      fun _ atWrite => by rw [uRipNat] at atWrite; simp [ReleasePC.frameWrites] at atWrite,
      fun _ _ _ _ sends => by rw [uSite] at sends; simp [Site.writes] at sends,
      fun _ atRead => by rw [uSite] at atRead; contradiction,
      fun _ sends => by rw [uSite] at sends; simp [Site.writes] at sends,
      fun _ atRead => by rw [uSite] at atRead; contradiction,
      fun _ sends => by rw [uSite] at sends; simp [Site.writes] at sends,
      fun _ lo hi => by rw [uRipNat] at lo hi; simp [ReleasePC.recordScrub] at lo hi,
      fun _ atSite => by rw [uSite] at atSite; simp at atSite⟩
  -- 6. AttemptRefinement
  have noExecE : ∀ tid : Tid, 1 < tid.val → executed e tid = false := by
    intro tid lo
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    simp [executed, e, call.selected, ne]
  have parentSelE : ∀ tid : Tid, 1 < tid.val → childSelected tid e = false := by
    intro tid lo
    have ne : pid1 ≠ tid := by rintro rfl; contradiction
    simp [childSelected, e, call.selected, ne]
  have uProcEq : ∀ tid : Tid, 1 < tid.val → e.after.external.process? tid.toProcessId = e.before.external.process? tid.toProcessId := by
    intro tid _; dsimp only [e]; simp [KernelData.process?, uProcs]
  have attRef : AttemptRefinement installed (history (h ++ [e])) := by
    rcases monCases with ⟨_, _, attSame⟩ | ⟨t', _, ⟨_, _, attSame⟩ | ⟨_, _, attMod⟩⟩
    · exact Successor.attempts_quiet_syscall (e := e) inv.endpoint.refined.attempts rfl attSame
        (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide)
        (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide)
        (Successor.sinkRead_none_of_nr (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide))
        noExecE parentSelE rfl (fun tid lo => uTaskOther tid (by rintro rfl; contradiction)) uProcEq
    · exact Successor.attempts_quiet_syscall (e := e) inv.endpoint.refined.attempts rfl attSame
        (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide)
        (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide)
        (Successor.sinkRead_none_of_nr (by intro c hc _; rw [eCall] at hc; cases hc; dsimp only; decide))
        noExecE parentSelE rfl (fun tid lo => uTaskOther tid (by rintro rfl; contradiction)) uProcEq
    · exact attempts_clock_update inv eCall cut.attemptAt cut.noChild attMod
        (fun tid lo => uTaskOther tid (by rintro rfl; contradiction)) uProcEq
  -- 7. MachineControl
  have m := inv.endpoint.refined.machine
  have imageLayout : Control.ImageLayout (h ++ [e]) u := by
    obtain ⟨arg, cfg, choice, vm0, boot, atVM, bound, mapped⟩ := m.images.source
    cases Option.some.inj (atVM.symm.trans vm)
    refine ⟨?_, arg, cfg, choice, space, ?_, uSpace0, by rw [uBacking, nextPageEq]; exact bound, ?_⟩
    · intro t ht
      cases Option.some.inj (newTask.symm.trans ht)
      exact taskSp
    · cases h with
      | nil => exact (nonempty rfl).elim
      | cons _ _ => exact boot
    · intro seg hseg off hoff
      obtain ⟨mapEq, byteEq⟩ := mapped seg hseg off hoff
      refine ⟨mapEq, fun ro file => ?_⟩
      rw [uBacking]
      have away : ∀ j < bytes.length, seg.vaddr + off ≠ 0x447bb0 + j := by
        intro j hj eqAddr
        obtain ⟨sp1, m1, _, vm1, page1, _, w1, _, _, _⟩ := clock_buf_bss inv
        cases Option.some.inj (vm1.symm.trans vm)
        have sameP : (0x447bb0 + j) / BackingStore.pageSize = 0x447bb0 / BackingStore.pageSize := by
          simp only [BackingStore.pageSize]; omega
        have mapJ : space.mappingAt? (0x447bb0 + j) = some m1 := by
          unfold AddressSpace.mappingAt? at page1 ⊢; rw [sameP]; exact page1
        obtain ⟨sp2, m2, _, vm2, page2, _, perm2, _, _⟩ := m.images.segment hseg hoff
        cases Option.some.inj (vm2.symm.trans vm)
        rw [eqAddr] at page2
        cases Option.some.inj (page2.symm.trans mapJ)
        rw [perm2, ro] at w1; contradiction
      exact ((awayFrame away).1).trans (byteEq ro file)
  have scrub : Control.ScrubProgress (h ++ [e]) u := by
    have cap := Control.activeContext uUser.1 uUser.2
    have noScrubS : Control.scrubContext s = none := by
      have ph : call.task.phase = .syscall call.entry := pending_phase call
      simp [Control.scrubContext, oldTask, ph]
    constructor
    · intro ctx found site
      cases Option.some.inj (cap.symm.trans found)
      change u.RIP.toNat ∈ _ at site
      rw [uRipNat] at site; simp [ReleasePC.stos] at site
    · intro pre edge tail split peer ctx live
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior, last, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
        rw [noScrubS] at live; contradiction
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live
    · rintro (⟨ctx, live, cutP⟩ | ⟨z, mem, pause⟩)
      · cases Option.some.inj (cap.symm.trans live)
        change u.RIP.toNat ∈ _ at cutP
        rw [uRipNat] at cutP; simp [ReleasePC.pauseLoop] at cutP
      · rcases List.mem_append.mp mem with past | last
        · exact (cut.notPaused z past pause).elim
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨ctx, live, _⟩ := pause
          rw [noScrubS] at live; contradiction
    · rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, phase, _⟩)
      · cases Option.some.inj (cap.symm.trans live)
        change u.RIP = _ at rep; rw [uRip] at rep; contradiction
      · cases Option.some.inj (cap.symm.trans live)
        change u.RIP.toNat ∈ _ at loop
        rw [uRipNat] at loop; simp [ReleasePC.pauseLoop] at loop
      · rw [newTask] at lookup; cases lookup
        rcases phase with ph | ph <;> contradiction
  have privWrites : Control.PrivateWrites u.external :=
    ⟨by simpa only [KernelData.space?, uSpaces] using m.privateWrites.anonymous,
     by simpa only [KernelData.space?, uSpaces, uFiles] using m.privateWrites.disjoint⟩
  have privBacking : Control.PrivateBacking u :=
    m.backingPages.of_frame (by simp only [KernelData.space?, uSpaces])
      (by rw [uBacking, nextPageEq]; exact Nat.le_refl _)
  have setupU : VM.SyscallSetup u := by
    rw [uEq]
    exact cut.setup.install (call.entry.complete v) 3 (call.entry.complete v).RIP _
  have readyU : ReadyToStepAt 0 true u := by
    rw [uEq]
    exact cut.ready v _
  have stackRead : Readable u.external (stackPtr u) 8 := by
    have spVal : stackPtr u = BitVec.ofNat 64 (Control.phaseSP - 8) := BitVec.eq_of_toNat_eq uRsp
    rw [spVal]
    let bss : Loader.LoadSegment := ⟨6, 0, 0x408000, 0, 0x14c728, 4096⟩
    have member : bss ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine ⟨by decide, fun j lt => ?_⟩
    have bound : (BitVec.ofNat 64 (Control.phaseSP - 8)).toNat + j - 0x408000 < bss.memsz := by
      change 0x4479c8 + j - 0x408000 < 0x14c728; omega
    obtain ⟨sp', m', bp', vm', page', back', perm', _, _⟩ := m.images.segment member bound
    cases Option.some.inj (vm'.symm.trans vm)
    have curSp : LinuxUserProofs.Memory.space u.external = space := by
      simp [LinuxUserProofs.Memory.space, KernelData.currentSpace?, KernelData.currentTask?, uCur, newTask, taskSp, uSpace0]
    have addrEq : bss.vaddr + ((BitVec.ofNat 64 (Control.phaseSP - 8)).toNat + j - 0x408000) =
        (BitVec.ofNat 64 (Control.phaseSP - 8)).toNat + j := by
      change 0x408000 + (0x4479c8 + j - 0x408000) = 0x4479c8 + j; omega
    refine ⟨m', by simpa only [curSp, addrEq] using page', ?_⟩
    change m'.pagePermissions.allows .read = true
    cases kind : m'.kind <;> cases state : m'.fileState <;>
      simp [AddressSpace.Mapping.pagePermissions, back', kind, state, perm', bss,
        AddressSpace.Permissions.allows, Loader.LoadSegment.permissions, Loader.PF_R, Loader.PF_W, Loader.PF_X]
  have stackLow : (stackTop u).toNat < LinuxUserProofs.Memory.userLimit := by
    have spVal : stackPtr u = BitVec.ofNat 64 (Control.phaseSP - 8) := BitVec.eq_of_toNat_eq uRsp
    have loadEq : memLoad u.external (BitVec.ofNat 64 (Control.phaseSP - 8)) 64 =
        memLoad s.external (BitVec.ofNat 64 (Control.phaseSP - 8)) 64 := by
      apply memLoad_congr
      intro j hj
      have jLt : j < 8 := by omega
      have curSpU : u.external.currentSpace? = some space := by
        simp [KernelData.currentSpace?, KernelData.currentTask?, uCur, newTask, taskSp, uSpace0]
      have curSpS : s.external.currentSpace? = some space := by
        simp [KernelData.currentSpace?, KernelData.currentTask?, call.selected, oldTask, taskSp, vm]
      have addrEq : ((BitVec.ofNat 64 (Control.phaseSP - 8)) + BitVec.ofNat 64 j).toNat = 0x4479c8 + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        change (0x4479c8 % 2^64 + j % 2^64) % 2^64 = 0x4479c8 + j; omega
      have away : ∀ k < bytes.length, (0x4479c8 + j) ≠ 0x447bb0 + k := fun k _ => by omega
      have byteEq := (awayFrame away).2
      have lowU : ((BitVec.ofNat 64 (Control.phaseSP - 8)) + BitVec.ofNat 64 j).toNat < LinuxUserProofs.Memory.userLimit := by
        rw [addrEq]; unfold LinuxUserProofs.Memory.userLimit; omega
      simp only [memByte_kernel _ _ lowU, addrEq, LinuxUserProofs.Memory.space, curSpU, curSpS, Option.getD_some, uBacking]
      exact byteEq
    change (memLoad u.external (stackPtr u) 64).toNat < _
    rw [spVal, loadEq]
    exact cut.retAddr
  have machineOk : Control.MachineControl (h ++ [e]) u :=
    Successor.machine_of_layout imageLayout scrub (Successor.dispatcher_main uUser (uRip ▸ by decide))
      privWrites privBacking (fun _ => setupU)
      (fun _ => .inl (clock_ret_instruction uRip readyU stackRead stackLow))
  -- 8. KillCut & ChildLifetime
  have killOk : KillCut installed (h ++ [e]) u := by
    refine ⟨fun _ hit => by rw [uRipNat] at hit; simp [ReleasePC.killCalls] at hit,
      fun _ hit => by rw [uRipNat] at hit; simp [ReleasePC.killSyscall] at hit, ?_⟩
    intro t ent ht ph
    rw [newTask] at ht; cases ht
    rcases ph with ph | ⟨_, ph⟩ <;> contradiction
  have taskKeys : ∀ t, t ∈ u.external.tasks → t ∈ s.external.tasks := by
    intro t ht
    by_cases eq : t = pid1
    · subst eq
      have hget : s.external.tasks[pid1]? = some call.task := by
        simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using oldTask
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some hget)
    · have lookup := Std.TreeMap.mem_iff_isSome_getElem?.mp ht
      have same : s.external.tasks[t]? = u.external.tasks[t]? := by
        simpa [KernelData.task?, Std.TreeMap.get?_eq_getElem?] using (uTaskOther t eq).symm
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (same.symm ▸ lookup)
  have childAfterEq : childAfter (outstandingChild h) e = outstandingChild h := by
    dsimp only [childAfter, e]; rw [eCall]; rfl
  have lifeOk : ChildLifetime (h ++ [e]) u :=
    inv.endpoint.refined.lifetime.advance (e := e) childAfterEq taskKeys (by rw [uProcs]; exact fun _ h => h)
      (fun _ _ _ _ => by rw [uRip]; exact .inl (by decide))
  -- 9. Pid1SignalsQuiet, Pid1ProcessFacts, NoKvm
  have quietAfter : Cleanup.Pid1SignalsQuiet u.external := by
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [newTask] at ht; cases ht
      exact inv.endpoint.pid1Quiet.task call.task oldTask
    · intro p hp
      exact inv.endpoint.pid1Quiet.group p (by simpa only [KernelData.process?, uProcs] using hp)
  have procAfter : Pid1ProcessFacts u.external := by
    obtain ⟨t0, ht0, gp0, ex0, sec0⟩ := inv.endpoint.pid1Process.task
    cases Option.some.inj (ht0.symm.trans oldTask)
    exact ⟨by rw [hExt]; exact inv.endpoint.pid1Process.rootNamespace,
      by rw [hExt]; exact inv.endpoint.pid1Process.reaper,
      ⟨{call.task with phase := .user}, newTask, gp0, rfl, sec0⟩,
      by simpa only [KernelData.process?, uProcs] using inv.endpoint.pid1Process.group⟩
  have noKvmAfter : VM.NoKvm u.external :=
    ⟨by rw [uOpenFiles]; exact inv.endpoint.noKvm.files, by rw [uKvm]; exact inv.endpoint.noKvm.vms⟩
  -- 10. Assemble Effect and GatePost
  have endpointOk : Endpoint installed (h ++ [e]) u w :=
    ⟨cuts, tailSource_quiet inv.endpoint.tail frames raw, channelsOk, monValid,
     by rw [raw, plan]; exact inv.endpoint.bytes,
     same_nsm sources (congrArg Prod.fst ns) inv.endpoint.nsm,
     socketsAfter, overflowOk, ⟨fun _ => wireRef, attRef, machineOk, killOk, lifeOk⟩,
     quietAfter, procAfter, noKvmAfter⟩
  have effectOk : Effect installed h w e w :=
    ⟨edgeFacts, endpointOk, sources.extend, fun seen => (noPriorOverflow seen).elim,
     by rw [plan]; exact .keep rfl rfl,
    inv.index_of_keep plan (.noSent plan (.of_nonwrite eCall (by decide : (228 : Nat) ≠ 1)))⟩
  exact ⟨w, effectOk, .inl plan, fun bad => (bad (congrArg Prod.fst ns)).elim⟩

/-! ## Assembly into `SiteEmission MachineInv .deadlines` -/

/-- Every emitting step at `.deadlines` is the pending `clock_gettime(CLOCK_MONOTONIC, phaseSP + 0x1e0)`
reply arriving with `DeadlinesClockCut`. -/
def DeadlinesEmittingArrival : Prop :=
  ∀ h s w d u es, Invariant installed h s w → MachineInv s →
    NetworkDecision d = false → engineTurn s d = false →
    gateSite h s d = .deadlines → Engine.step P s d = .next u es →
    Emitting h s d →
    ∃ answers call keys attemptIdx attempt, d = .reply answers ∧
      DeadlinesClockCut h s call keys attemptIdx attempt

/-- Assemble `SiteEmission MachineInv .deadlines` from `DeadlinesEmittingArrival`. -/
theorem siteDeadlines_of_arrival (arrive : DeadlinesEmittingArrival) :
    SiteEmission MachineInv .deadlines := by
  intro h s w d u es inv mi net turn atSite step emitting
  obtain ⟨answers, call, keys, attemptIdx, attempt, rfl, cut⟩ :=
    arrive h s w d u es inv mi net turn atSite step emitting
  exact clock_reply_post inv (gateSite_parent_of_ne_launch atSite (by decide)) cut step

end ProvableZdr.Gate.Proof.Launch
