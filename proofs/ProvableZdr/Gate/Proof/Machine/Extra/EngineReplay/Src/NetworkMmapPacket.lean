import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkMmapSource

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.VM

private def placement (sp : AddressSpace) (low : Nat) (form : Mmap.Form) :
    List Answer → Except Stop (Mmap.Choice sp low args form × List Answer)
  | [] => .error (.input .missing)
  | .value addr :: rest => if ok : args.Candidate sp low addr then .ok (.allocated ⟨addr,ok⟩,rest)
      else .error (.input .invalid)
  | .error err :: rest => if ok : form.mayFailWith args err = true then .ok (.failed err ok,rest)
      else .error (.input .invalid)
  | _ => .error (.input .invalid)

private theorem readPlacement (sp low form) (c : Context) :
    (Mmap.Choice.read sp low args form).run c = (placement sp low form c.answers).map
      (fun (ch,rest) => (ch,{c with answers := rest})) := by
  cases c with
  | mk k answers events growth cpu =>
    cases answers with
    | nil => rfl
    | cons a rest =>
      cases a with
      | value addr =>
        by_cases ok : args.Candidate sp low addr <;> simp [Mmap.Choice.read,readAnswer,placement,ok] <;> rfl
      | error err =>
        have fixed : args.replaces = false := rfl
        by_cases ok : form.mayFailWith args err = true <;>
          simp [Mmap.Choice.read,readAnswer,placement,fixed,ok] <;> rfl
      | bytes | ok | flag | yield | interrupt => rfl

inductive Action where
  | keep (value : BitVec 64)
  | install (file : FileId) (address : Nat) (mayWrite : Bool)

def Action.value : Action → BitVec 64
  | .keep value => value
  | .install _ addr _ => BitVec.ofNat 64 addr

def Action.kernel (action : Action) (k : KernelData) (sid : AddressSpaceId) : KernelData :=
  match action with
  | .keep _ => k
  | .install file addr writable => Mmap.mapFilePages k sid args file addr writable ⟨0,Nat.zero_le _⟩

theorem Action.rows (action : Action) (k : KernelData) (sid : AddressSpaceId) :
    let u := action.kernel k sid
    u.current = k.current ∧ u.tasks = k.tasks ∧ u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm := by
  cases action with
  | keep => exact ⟨rfl,rfl,rfl,rfl⟩
  | install file addr w =>
    dsimp only [Action.kernel,Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true]
    have sync (f : AddressSpace → AddressSpace) :
        let v := (k.modifySpace sid f).syncFile file
        v.current = k.current ∧ v.tasks = k.tasks ∧ v.openFiles = k.openFiles ∧ v.drivers.kvm = k.drivers.kvm := by
      let m := k.modifySpace sid f
      exact ⟨(Handlers.syncFile m file).current,(Handlers.syncFile m file).tasks,
        (BssStep.syncFile_meta m file).2.2.1,(BssStep.syncFile_meta m file).2.2.2.2.1⟩
    simp only [Nat.zero_mul,ite_true]
    exact sync _

/-- `Mmap.selectFile` with the `cap_mmap_addr` floor given (lean-x86), for a choice at any
floor and form: the selection reads the kernel only for the effect of a refusal. -/
private def selectAt (cap : Nat) (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (arguments : Mmap.Arguments) (src : Mmap.Source) {low form} (ch : Mmap.Choice sp low arguments form) :
    Except Syscalls.Effect (FileId × Nat × Bool) :=
  match src with
  | .badDescriptor => .error (.returning Errno.EBADF.result k)
  | .file file md o => ch.resolve k sid (Mmap.validateFile sp cap arguments · md o) .error
      (fun address => .ok (file,address,Mmap.sharedMayWrite md o))

private theorem selectFile_eq (k : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (arguments : Mmap.Arguments) (src : Mmap.Source)
    (ch : Mmap.Choice sp k.placementFloor arguments
      (.ofFile arguments src.waits (src.preUnmapRefused sp k.capMmapFloor arguments))) :
    Mmap.selectFile k sid sp arguments src ch = selectAt k.capMmapFloor k sid sp arguments src ch := by
  cases src <;> rfl

/-- This mapping never replaces an existing range. Placement errors retain the input kernel. -/
private theorem select {low form} (cap : Nat) (k ref : KernelData) (sid : AddressSpaceId) (sp : AddressSpace)
    (arguments : Mmap.Arguments) (fixed : arguments.replaces = false)
    (src : Mmap.Source) (ch : Mmap.Choice sp low arguments form) :
    selectAt cap k sid sp arguments src ch = (selectAt cap ref sid sp arguments src ch).mapError
      (fun e => Syscalls.Effect.returning e.value k) := by
  cases ch with
  | failedAfterUnmap _ replaces _ => simp [fixed] at replaces
  | failed _ _ =>
    cases src <;> simp only [selectAt,Mmap.Choice.resolve,fixed,Bool.false_and,Bool.false_eq_true,↓reduceIte,
      Except.mapError,bind,Except.bind] <;> first | rfl | (split <;> rfl)
  | allocated addr =>
    cases src <;> simp only [selectAt,Mmap.Choice.resolve,fixed,Bool.false_eq_true,↓reduceIte,
      Except.mapError] <;> first | rfl | (split <;> rfl)

/-- `executeFile`'s hugetlbfs check after the placement (lean-x86): a placed mapping of a
regular file that may be on hugetlbfs is a gap. -/
private def hugetlbfsPlaced (fs : FileSystem) (src : Mmap.Source) {sp low form}
    (ch : Mmap.Choice sp low args form) : Bool :=
  match src with
  | .file file md _ => (ch matches .allocated _) && md.kind == .regular && fs.mayBeOnHugetlbfs file
  | .badDescriptor => false

private def commit {low form} (cap : Nat) (fs : FileSystem) (charge : FileId → Option String)
    (sid : AddressSpaceId) (sp : AddressSpace) (src : Mmap.Source) (ch : Mmap.Choice sp low args form) :
    Except Stop Action :=
  if hugetlbfsPlaced fs src ch then .error (.gap Mmap.hugetlbfsGap) else
  match selectAt cap default sid sp args src ch with
  | .error eff => .ok (.keep eff.value)
  | .ok (file,addr,writable) =>
    match charge file with
      | some reason => .error (.gap reason)
      | none => .ok (.install file addr writable)

private def decode (fs : FileSystem) (low cap : Nat)
    (charge : FileId → Option String) (sid : AddressSpaceId) (sp : AddressSpace)
    (desc : Option (FileId × OpenFile)) (answers : List Answer) : Except Stop (Action × List Answer) := do
  let src ← source fs desc
  let (ch,rest) ← placement sp low (.ofFile args src.waits (src.preUnmapRefused sp cap args)) answers
  let action ← commit cap fs charge sid sp src ch
  return (action,rest)

def packet (k : KernelData) (t : Task) (sp : AddressSpace) (desc : Option (FileId × OpenFile))
    (answers : List Answer) : Except Stop (Action × List Answer) :=
  decode k.fileSystem k.placementFloor k.capMmapFloor (Mmap.chargeGap? k) t.space sp desc answers

/-- Network activity changes none of the packet inputs. -/
theorem packet_eq {s u : KernelState} {id event log} (net : Engine.step P s (.network id event) = .next u log)
    (t sp desc answers) : packet u.external t sp desc answers = packet s.external t sp desc answers := by
  have project := network_view net
  have fs : u.external.fileSystem = s.external.fileSystem := congrArg (fun v : EngineSocketView => v.machine.external.fileSystem) project
  have minimum : u.external.placementFloor = s.external.placementFloor :=
    congrArg (fun v : EngineSocketView => v.machine.external.placementFloor) project
  have cap : u.external.capMmapFloor = s.external.capMmapFloor :=
    congrArg (fun v : EngineSocketView => v.machine.external.capMmapFloor) project
  have charge (f) : Mmap.chargeGap? u.external f = Mmap.chargeGap? s.external f := by
    simp only [Mmap.chargeGap?,fs,show u.external.overcommit = s.external.overcommit from
      congrArg (fun v : EngineSocketView => v.machine.external.overcommit) project]
  unfold packet
  rw [fs,minimum,cap,funext charge]

theorem body {k t sp table desc} (current : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (files : k.currentFileTable? = some table) (lookup : Lookup k table desc) (answers : List Answer) :
    let c : Context := {kernel := k,answers,cpu := profileCpu}
    (Mmap.execute args).run c = (packet k t sp desc answers).map
      (fun (act,rest) => (act.value,{c with kernel := act.kernel k t.space,answers := rest})) := by
  intro c
  rw [dispatch current files lookup c rfl]
  have supported : Mmap.fileSupported args = true := rfl
  have aligned : args.offset.toNat % BackingStore.pageSize = 0 := rfl
  have fixed : args.replaces = false := rfl
  simp only [Mmap.executeFile,supported,Bool.not_true,Bool.false_eq_true,↓reduceIte,getCurrentTask,getAddressSpace,
    getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,show c.kernel = k from rfl,current,space,files,
    aligned,bne_self_eq_false,pure_bind,resolve lookup c,packet,decode]
  cases resolved : source k.fileSystem desc with
  | error err => rfl
  | ok src =>
    have noExec : args.permissions.execute = false := rfl
    dsimp only [Except.map,bind,Except.bind]
    cases src with
    | badDescriptor =>
      dsimp only
      change (StateT.run (Mmap.Choice.read sp k.placementFloor args _) c >>= _) = _
      rw [readPlacement]
      cases place : placement sp k.placementFloor _ answers with
      | error err => rfl
      | ok pair =>
        obtain ⟨ch,rest⟩ := pair
        dsimp only [Except.map,bind,Except.bind]
        rw [selectFile_eq,select k.capMmapFloor k default _ _ args fixed]
        simp only [commit,hugetlbfsPlaced,Bool.false_eq_true,↓reduceIte]
        generalize selectAt k.capMmapFloor (default : KernelData) t.space sp args _ ch = result
        cases result with
        | error eff => rfl
        | ok out =>
          obtain ⟨file,addr,w⟩ := out
          have sync : Mmap.syncRefused k file args = false := rfl
          simp only [Except.mapError,sync,Bool.false_eq_true,ite_false]
          cases gap : Mmap.chargeGap? k file with
          | some reason => rfl
          | none =>
            simp only [Mmap.PopulatedCount.read,show Mmap.populatesCopies args = false from rfl,
              Bool.not_false,↓reduceIte,c,Action.value,Action.kernel,Mmap.installFile,
              Effect.returning,applyEffect,pure,Except.pure,StateT.pure,StateT.bind,bind,Except.bind]
            rfl
    | file f md o =>
      dsimp only
      simp only [noExec,fixed,Bool.and_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      change (StateT.run (Mmap.Choice.read sp k.placementFloor args _) c >>= _) = _
      rw [readPlacement]
      cases place : placement sp k.placementFloor _ answers with
      | error err => rfl
      | ok pair =>
        obtain ⟨ch,rest⟩ := pair
        dsimp only [Except.map,bind,Except.bind]
        rw [selectFile_eq,select k.capMmapFloor k default _ _ args fixed]
        dsimp only [commit]
        -- The selection, generalized while the choice is still a variable: once the choice is an
        -- allocation, the kernel would compare the two selections through `validateFile`.
        generalize selectAt k.capMmapFloor (default : KernelData) t.space sp args (.file f md o) ch = result
        -- lean-x86: the hugetlbfs check after the placement, the same condition on both sides
        cases ch with
        | failedAfterUnmap _ replaces _ => simp [fixed] at replaces
        | failed err allowed =>
          simp only [hugetlbfsPlaced,Bool.false_and,Bool.false_eq_true,↓reduceIte]
          cases result with
          | error eff => rfl
          | ok out =>
            obtain ⟨file,addr,w⟩ := out
            have sync : Mmap.syncRefused k file args = false := rfl
            simp only [Except.mapError,sync,Bool.false_eq_true,ite_false]
            cases gap : Mmap.chargeGap? k file with
            | some reason => rfl
            | none =>
              simp only [Mmap.PopulatedCount.read,show Mmap.populatesCopies args = false from rfl,
                Bool.not_false,↓reduceIte,c,Action.value,Action.kernel,Mmap.installFile,
                Effect.returning,applyEffect,pure,Except.pure,StateT.pure,StateT.bind,bind,Except.bind]
              rfl
        | allocated addr =>
          simp only [hugetlbfsPlaced,Bool.true_and]
          split
          · rfl
          cases result with
          | error eff => rfl
          | ok out =>
            obtain ⟨file,addr,w⟩ := out
            have sync : Mmap.syncRefused k file args = false := rfl
            simp only [Except.mapError,sync,Bool.false_eq_true,ite_false]
            cases gap : Mmap.chargeGap? k file with
            | some reason => rfl
            | none =>
              simp only [Mmap.PopulatedCount.read,show Mmap.populatesCopies args = false from rfl,
                Bool.not_false,↓reduceIte,c,Action.value,Action.kernel,Mmap.installFile,
                Effect.returning,applyEffect,pure,Except.pure,StateT.pure,StateT.bind,bind,Except.bind]
              rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkHeap.FileMap
