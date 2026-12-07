import ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps

/-! # PID 1's `open("/dev/nsm")` installs the NSM device

When PID 1's `open` (2) names `/dev/nsm` and succeeds, every descriptor slot that was free before
the call and is held after it holds the NSM device. The route is the one of `slots_for_path` and
`choice_slots` (`Machine/Pid1Cases/Steps.lean`, private there), with the slot table replaced by
`NsmFresh`. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Reply
open LinuxUser.Syscalls.Files

/-- A private declaration of `Machine/Pid1Cases/Steps.lean` (namespace `ProvableZdr.Gate.Proof.Pid1Cases`). -/
local macro "p1c%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
    (`ProvableZdr.Gate.Proof.Pid1Cases ++ n.getId)))

/-- `p1c%` with explicit implicit arguments. -/
local macro "p1c@" n:ident args:term:max* : term => do
  let i := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps
    (`ProvableZdr.Gate.Proof.Pid1Cases ++ n.getId))
  `(@$i $args*)

/-- Every slot of PID 1 that is free in `s` and held in `k` holds the NSM device. -/
def NsmFresh (s : KernelState) (k : KernelData) : Prop :=
  ∀ n f, Pid1SlotFree s n → descriptorFile? {s with external := k} pid1 n = some f →
    f.target = .driver (.nsm 2)

theorem nsmFresh_self (s : KernelState) : NsmFresh s s.external := by
  intro n f free held
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held
  obtain ⟨task, found, table, tabled, entry, slot, _⟩ := held
  have vacant := free task table found tabled
  simp [FileTable.occupied, slot, -Std.TreeMap.get?_eq_getElem?] at vacant

theorem NsmFresh.of_back {s : KernelState} {k u : KernelData} (old : NsmFresh s k)
    (back : Pid1SlotsBack k u) : NsmFresh s u := by
  intro n f free held
  obtain ⟨before, was, _, kept⟩ :=
    Pid1SlotsBack.held (s := {s with external := k}) (u := {s with external := u}) back held
  rw [old n before free was] at kept
  exact kept.eq ⟨nofun, nofun, nofun⟩

/-- `choice_slots` for the NSM path, with `NsmFresh` for the slot table. -/
theorem choice_nsm {s : KernelState} {t minor} {rs : Open.Resources} {req : Open.Request}
    (tree : (p1c% OpenTree) s.external.fileSystem minor)
    (valid : Driver.validDynamicMinor minor = true)
    (found : s.external.task? pid1 = some t) (tableId : rs.fileTableId = t.fileTable)
    (tabled : s.external.fileTable? t.fileTable = some rs.fileTable)
    (copied : copyPath rs.space s.external.backing req.pathAddress =
      .copied ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm)))
    (ordinary : req.pathOnly = false)
    (choice : Open.Choice s.external rs req) :
    NsmFresh s (Open.effect s.external rs req choice).kernel := by
  have pathEq {path} (ok : Open.prepare s.external rs req = .ready path) :
      path = (p1c% OpenPath.bytes) (p1c% OpenPath.nsm) := by
    unfold Open.prepare at ok
    rw [copied] at ok
    repeat' first | contradiction | (cases ok; rfl) | split at ok
  have lookup := (p1c% lookup_paths) tree (p1c% OpenPath.nsm) rs req
  have installed {mid : KernelData} (quiet : Quiet s.external mid) (fd : Nat)
      (target : OpenTarget) (nsm : target = .driver (.nsm 2)) :
      NsmFresh s (mid.installOpenFile rs.fileTableId fd
        ⟨target, 0, Open.openStatus req.flags⟩ (req.flags &&& OpenFlags.O_CLOEXEC != 0)) := by
    rw [tableId]
    have prior : NsmFresh s mid := (nsmFresh_self s).of_back (.of_kept quiet.kept)
    have found' : mid.task? pid1 = some t := by
      simpa only [KernelData.task?, quiet.tasks] using found
    have tabled' : mid.fileTable? t.fileTable = some rs.fileTable := by
      simpa only [KernelData.fileTable?, quiet.tables] using tabled
    intro n f free held
    rw [descriptorFile?_installed s mid found' tabled' fd _ _ n] at held
    split at held
    · cases held
      exact nsm
    · exact prior n f free held
  cases choice with
  | openedExisting res path prep file md hit _ target next opened =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    change (file = 2 ∧ md = Boot.nsmMetadata minor) at lookup
    obtain ⟨rfl, rfl⟩ := lookup
    have targetEq := (p1c% nsm_opened) valid ordinary opened
    have same := (Opens.opened_source opened).1
    subst next
    simp only [Open.effect, Files.truncate_on_open_eq]
    split
    · exact installed (Opens.Quiet.truncate _ _ _ _) _ _ targetEq
    · exact installed (.refl _) _ _ targetEq
  | created res path prep parent name md hit inode _ =>
    obtain rfl := pathEq prep
    rw [hit] at lookup
    obtain ⟨⟨bad, _⟩, _⟩ := lookup
    cases bad
  | failed err why =>
    apply (nsmFresh_self s).of_back (Pid1SlotsBack.of_kept (Quiet.kept ?_))
    cases why <;> first
      | exact Quiet.same
      | exact Quiet.refl _
      | (rename_i stage; cases stage <;> first | exact Quiet.refl _ |
          exact Opens.Quiet.truncateContents _ _ _)

/-- PID 1's successful `open` of `/dev/nsm` installs the NSM device in every slot it fills: a
slot free before the call and held after it holds the NSM device. The pathname lies at least
sixteen bytes before the end of its page (no stack-growth retry), and the flags are not
`O_PATH`. -/
theorem pid1_open_nsm_target {h s w raw answers cpu r} (inv : Invariant installed h s w)
    (cur : s.external.current = some pid1)
    (stored : memory s pid1 raw.arg1.toNat 9 = some ("/dev/nsm".toUTF8.push 0))
    (within : raw.arg1.toNat % 4096 + 16 ≤ 4096)
    (ordinary : (Open.Arguments.decode raw).toRequest.pathOnly = false)
    (ran : Syscalls.execute s.external 2 raw answers cpu = .ok r)
    {n : Nat} {f : OpenFile} (free : Pid1SlotFree s n)
    (held : descriptorFile? {s with external := r.kernel} pid1 n = some f) :
    f.target = .driver (.nsm 2) := by
  obtain ⟨minor, valid, tree⟩ :=
    (p1c% openTree_history) inv.reached (fun e mem => (inv.edges e mem).files)
  obtain ⟨t, found⟩ : ∃ t, s.external.task? pid1 = some t := by
    cases hf : s.external.task? pid1 with
    | none => simp [memory, hf] at stored
    | some t => exact ⟨t, rfl⟩
  let req := (Open.Arguments.decode raw).toRequest
  have active : s.external.currentTask? = some t := by
    simp [KernelData.currentTask?, cur, found]
  have pstored : (p1c% OpenPath.stored) (p1c% OpenPath.nsm) s raw.arg1.toNat := by
    have len : ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm) ++ [0]).length = 9 := by decide +kernel
    have oct : octets ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm) ++ [0]) =
        "/dev/nsm".toUTF8.push 0 := by decide +kernel
    show memory s pid1 raw.arg1.toNat ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm) ++ [0]).length =
      some (octets ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm) ++ [0]))
    rw [len, oct]
    exact stored
  refine (Walk.dispatch_keeps (Φ := fun k => NsmFresh s k) (post := fun _ => True)
    (handler := Handler.returning fun args => growingStacks (Open.execute (Open.Arguments.decode args)))
    rfl (fun k u handled old => old.of_back (.of_replied handled.replied)) (fun body => ?_)
    ran).1 n f free held
  obtain ⟨_, inner, _⟩ := Walk.returning_run body
  have hasSpace : ∃ sp, s.external.space? t.space = some sp := by
    cases hit : s.external.space? t.space with
    | none => simp [memory, found, hit] at stored
    | some sp => exact ⟨sp, rfl⟩
  obtain ⟨sp, vm⟩ := hasSpace
  have bytes := (p1c% stored_bytes) found vm pstored
  have checked := (p1c@ direct_path_check (p1c% OpenPath.nsm)
    ⟨s.external,answers,[],some [],cpu⟩ t sp raw.arg1.toNat active vm bytes within)
  obtain ⟨last, direct, same⟩ :=
    Files.body_at_first_attempt req.execute ((p1c% direct_open) checked) inner
  obtain ⟨rs, choice, ⟨mid, read⟩, actual, _⟩ := Files.open_run_effect direct
  obtain ⟨_, caller, cur', _, idEq, spaceAt, tableAt, _⟩ := Files.open_resources_of_ok read
  have callerEq : caller = t := Option.some.inj (cur'.symm.trans active)
  subst caller
  change s.external.currentSpace? = some rs.space at spaceAt
  change s.external.currentFileTable? = some rs.fileTable at tableAt
  have vm' : s.external.space? t.space = some rs.space := by
    simpa only [KernelData.currentSpace?, active, Option.bind_some] using spaceAt
  have tab : s.external.fileTable? t.fileTable = some rs.fileTable := by
    simpa only [KernelData.currentFileTable?, active, Option.bind_some] using tableAt
  have copy := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
    ((p1c% OpenPath.bytes) (p1c% OpenPath.nsm)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ((p1c% stored_bytes) found vm' pstored)
  rw [← same, actual]
  exact ⟨choice_nsm tree valid found idEq tab copy ordinary choice, trivial⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
