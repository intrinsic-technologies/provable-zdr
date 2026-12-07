import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.TtyWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # The pipe table across a handler

`PipesEq k u` is the `tables.pipes` component of `HandlerTables` on its own, without premises: the
pipes of `u` are those of `k`. It is a preorder (`Pre`), so the walker (`hwalk`) proves
it for a whole handler from its kernel updates. The leaves:

- an update that leaves `pipes` alone, by unfolding it (`ttys_eq` closes `u.pipes = k.pipes` the
  same way it closes `u.ttys = k.ttys`);
- a kernel store (`KernelFrame.StoreEdits`: `copyToUser`, `copyFilePage(s)`, `failedStore`);
- a stack growth (`StackGrowth.grow`);
- `setSignalMask` (and the `retargetSignals` loop under it), which changes only tasks.

`writeUserScalar` and `writeUserBytesWithCount` are walked once and registered as `hwalk_lemma`.
`act_returning` and `pipes_growing` compose a body's walk with the return adapter and the
stack-growth retries. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-- The pipe table is unchanged. -/
def PipesEq (k u : KernelData) : Prop := u.pipes = k.pipes

instance : Pre PipesEq := ⟨fun _ => rfl, fun ab bc => Eq.trans bc ab⟩

namespace PipesEq

theorem of_stores {k u : KernelData} (h : StoreEdits k u) : PipesEq k u := by
  induction h with
  | refl k => rfl
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
    obtain ⟨_, _, ⟨_, _⟩, made, eq⟩ := copied
    cases eq
    unfold AddressSpace.copyFilePage at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at made
    obtain ⟨rfl, rfl⟩ := made
    rfl
  | backing _ _ => rfl
  | trans _ _ one two => exact Eq.trans two one

theorem copyToUser {k u : KernelData} {addr bytes}
    (copied : k.copyToUser addr bytes = some u) : PipesEq k u :=
  of_stores (StoreEdits.copy copied)

theorem copyFilePage_eq {k u : KernelData} {id n}
    (copied : k.copyFilePage id n = some u) : PipesEq k u :=
  of_stores (StoreEdits.page copied)

theorem copyFilePage (k : KernelData) (id : AddressSpaceId) (n : Nat) :
    PipesEq k ((k.copyFilePage id n).getD k) := by
  cases copied : k.copyFilePage id n with
  | none => rfl
  | some u => exact copyFilePage_eq copied

theorem copyFilePages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    PipesEq k (k.copyFilePages id addr n) := of_stores (StoreEdits.pages k id addr n)

theorem failedStore (k : KernelData) (addr n : Nat) : PipesEq k (k.failedStore addr n) :=
  of_stores (StoreEdits.failedStore k addr n)

theorem grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    PipesEq k (StackGrowth.grow k id start count perm kind) := by
  unfold PipesEq StackGrowth.grow
  split <;> rfl

end PipesEq

/-! ## `setSignalMask` -/

/-- The fields a handler frame watches. -/
def fieldsOf (k : KernelData) :=
  (k.ttys, k.fileSystem, k.backing, k.spaces, k.pipes, k.openFiles, k.drivers.kvm)

private theorem retarget_fields (k : KernelData) (tid t mask) :
    fieldsOf (k.retargetSignals tid t mask) = fieldsOf k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => fieldsOf b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

/-- `setSignalMask` changes only tasks. -/
theorem setSignalMask_fields (k : KernelData) (tid mask) :
    fieldsOf (k.setSignalMask tid mask) = fieldsOf k := by
  unfold KernelData.setSignalMask
  simp only [Id.run]
  repeat' first | rfl | exact retarget_fields k tid _ _ | split

theorem PipesEq.setSignalMask (k : KernelData) (tid mask) : PipesEq k (k.setSignalMask tid mask) := by
  have h := setSignalMask_fields k tid mask
  simp only [fieldsOf, Prod.mk.injEq] at h
  exact h.2.2.2.2.1

/-! ## The walk -/

/-- A leaf `PipesEq a u` where an equation `f m … = some (… u …)` produced `u`. -/
macro "pipes_eq_of" t:term : tactic =>
  `(tactic| with_reducible refine (Pre.trans (R := PipesEq) ?_ ($t (by with_reducible assumption))))

/-- The relation's closers for `PipesEq k u`. -/
macro "pipes_base" : tactic => `(tactic| first
  | with_reducible exact (Pre.refl (R := PipesEq) _)
  | pipes_eq_of PipesEq.copyToUser
  | pipes_eq_of PipesEq.copyFilePage_eq
  | with_reducible exact PipesEq.copyFilePage _ _ _
  | with_reducible exact PipesEq.copyFilePages _ _ _ _
  | with_reducible exact PipesEq.failedStore _ _ _
  | with_reducible exact PipesEq.grow _ _ _ _ _ _
  | with_reducible exact PipesEq.setSignalMask _ _ _
  | (show _ = _; ttys_eq; done)
  | (unfold PipesEq; ttys_eq; done))

/-- Close `PipesEq k u` by unfolding the update; results of `Option` and `Except` computations
are introduced with their equations. -/
macro "pipes_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | pipes_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; pipes_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); pipes_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); pipes_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pipes_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pipes_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipesEq _ _); pipes_leaf; done))

/-! ## Generic leaves

Steps of any walk that the walker has no rule for:

- `throwThe Stop`, the form `throw` takes in some handlers;
- the transfer methods of a driver file (`DriverFile.read?`, `DriverFile.write?`) and its `llseek`
  (`FileOperations.llseekRoute`): only the null device has transfer methods, and every one of these
  returns or stops without touching the kernel. -/

section
variable {R : KernelData → KernelData → Prop}

theorem from_throwThe {k : KernelData} {α : Type} (err : Stop) :
    From R k (throwThe Stop err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem from_throwThe_bind {k : KernelData} {α β : Type} (err : Stop) (f : α → SysM β) :
    From R k (throwThe Stop err >>= f) := by
  rintro _ _ _ _ ⟨⟩

theorem from_driverRead {k : KernelData} {file : DriverFile} {method}
    (h : file.read? = some method) (request : TransferRequest) : From R k (method request) := by
  cases file <;> simp only [DriverFile.read?, reduceCtorEq, Option.some.injEq] at h
  subst h
  rintro _ _ _ prior ⟨⟩
  exact prior

theorem from_driverWrite {k : KernelData} {file : DriverFile} {method}
    (h : file.write? = some method) (request : TransferRequest) : From R k (method request) := by
  cases file <;> simp only [DriverFile.write?, reduceCtorEq, Option.some.injEq] at h
  subst h
  rintro _ _ _ prior ⟨⟩
  exact prior

theorem from_driverLlseek [Pre R] {k : KernelData} (file : DriverFile) : From R k file.llseek := by
  cases file <;> simp only [DriverFile.llseek] <;>
    first | with_reducible exact From.stop (R := R) _ | with_reducible exact From.ret (R := R) _

theorem from_llseekRoute [Pre R] {k kernel : KernelData} {table} {descriptor : Files.DescriptorContext kernel table}
    {method : SysM Nat} (h : Files.FileOperations.llseekRoute descriptor = .method method) :
    From R k method := by
  unfold Files.FileOperations.llseekRoute at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact from_driverLlseek _)

end

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_throwThe _
    | with_reducible exact from_throwThe_bind _ _
    | with_reducible exact from_llseekRoute (by assumption)
    | with_reducible exact from_driverRead (by assumption) _
    | with_reducible exact from_driverWrite (by assumption) _)

/-! ## Shared subroutines -/

set_option maxHeartbeats 1000000 in
theorem pe_writeUserScalar (n a v) : Walk.Act PipesEq ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pe_writeUserScalar _ _ _))

set_option maxHeartbeats 1000000 in
theorem pe_writeUserBytesWithCount (a bs n full) :
    Walk.Act PipesEq (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (pe_writeUserBytesWithCount _ _ _ _))

/-! ## Composing a handler from its body -/

/-- A walk of a whole relation gives a walk of a weaker one. -/
theorem act_mono {R S : KernelData → KernelData → Prop} {α : Type} {op : SysM α}
    (weaker : ∀ k u, R k u → S k u) (h : Walk.Act R op) : Walk.Act S op :=
  fun ran => weaker _ _ (h ran)

theorem act_returning {R : KernelData → KernelData → Prop} [Pre R]
    {body : RawArguments → SysM (BitVec 64)} {raw : RawArguments} (h : Walk.Act R (body raw)) :
    Walk.Act R (Handler.returning body raw) := by
  with_reducible refine Walk.Act.of_from (R := R) (fun k => ?_)
  with_reducible exact Walk.From.returning (Walk.From.of_act h)

/-- A body walk gives the walk of its stack-growth retries. -/
theorem act_growing {R : KernelData → KernelData → Prop} [Pre R] {α : Type} {body : SysM α}
    (grow : ∀ k id start count perm kind, R k (StackGrowth.grow k id start count perm kind))
    (h : Walk.Act R body) : Walk.Act R (growingStacks body) := by
  with_reducible refine Walk.Act.of_from (R := R) (fun k => ?_)
  with_reducible exact Walk.From.growing grow (Walk.From.of_act h)

theorem pipes_growing {α : Type} {body : SysM α} (h : Walk.Act PipesEq body) :
    Walk.Act PipesEq (growingStacks body) := act_growing PipesEq.grow h

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
