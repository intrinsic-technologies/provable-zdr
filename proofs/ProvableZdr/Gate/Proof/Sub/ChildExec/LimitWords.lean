import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrder
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitStores

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath
open X86 X86.Helpers X86.UserProcess X86Proofs Census

def value : LimitCall → Nat
  | .stack => deployStackLimit
  | .core => 0
  | .nofile => Llama2c.nofileLimit
  | .addressSpace => Llama2c.asLimit
  | .data => Llama2c.dataLimit

/-- Three sites store immediate constants. AS and DATA take their limit
from the immediately preceding MOVABS to RAX. -/
def word (c : LimitCall) (s : KernelState) : BitVec 64 :=
  match c with
  | .addressSpace | .data => s.regValue .rax
  | _ => BitVec.ofNat 64 (value c)

def address (c : LimitCall) (second : Bool) : BitVec 64 :=
  0x4479d0 + c.storeOffset second

private noncomputable def site (c : LimitCall) (second : Bool) :=
  (postBody? (c.storePc second)).get (by cases c <;> cases second <;> rfl)

/-- A physical store from one of the ten measured instructions installs all
eight bytes in the current child's own user address space. -/
theorem stored_frame {s u tid p i es} (c : LimitCall) (second : Bool) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc second) (step : Engine.step P s (.run i) = .next u es) :
    taskBytes u tid (address c second).toNat (leBytes 8 (word c s).toNat) ∧
      u.regValue .rax = s.regValue .rax ∧
      ∀ j : Fin 8, taskByte u tid ((address c (!second)).toNat + j.val) =
        taskByte s tid ((address c (!second)).toNat + j.val) := by
  let row := site c second
  have position : postBody? (c.storePc second) = some row := by cases c <;> cases second <;> rfl
  have valid := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupOperands
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.PathState.body_valid) position path ref pc
  obtain ⟨_,ran,_,_,eff,written,_⟩ := post_body_step row held ref (user_execution_lookup ref)
    (path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1 i (path.cpu.ready ref i) pc valid
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  have sp : s.regValue .rsp = 0x4479d0 := by
    change stackPtr s = _
    rw [path.stack_at ref,pc,setupSp,ite_eq_right (by cases c <;> cases second <;> decide)]
  have mode : row.access = .store (c.storeOffset second) := by cases c <;> cases second <;> rfl
  rw [mode] at valid
  change (s.regValue .rsp + c.storeOffset second).toNat + 8 ≤ _ ∧
    Accessible .Memory_Write s.external (s.regValue .rsp + c.storeOffset second) 8 at valid
  rw [sp] at valid
  have same := written.trans (CallSetup.applyWrites_byteStores _ _)
  have cur : u.external.UserExecution tid := by
    rw [same]
    exact ⟨⟨ref.present⟩,ref.selected,ref.user,ref.spacePresent⟩
  have read : Readable u.external (address c second) 8 := by
    refine ⟨by cases c <;> cases second <;> decide, fun n hn => ?_⟩
    obtain ⟨m,mapped,writable⟩ := valid.2 n hn
    refine ⟨m,?_,?_⟩
    · rw [same]; exact mapped
    · change m.pagePermissions.write = true at writable
      simp [Machine.Platform.access,AddressSpace.Permissions.allows,writable]
  have stored : memLoad u.external (s.regValue .rsp + c.storeOffset second) 64 = word c s := by
    cases c <;> cases second <;> exact eff.writes
  rw [sp] at stored
  have bound : (address c second).toNat + 8 ≤ AddressSpace.userAddressLimit := by cases c <;> cases second <;> decide
  refine ⟨taskBytes_of_operand (n := 8) cur (word c s) bound read stored,?_,?_⟩
  · exact eff.agrees.agree (.reg 0) (by
      cases c <;> cases second <;> change Component.reg 0 ∉ [Component.mem _ _,.rip] <;> simp) rfl

  · have cls := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Body
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.body_write_class) position written
    rw [mode] at cls
    obtain ⟨_,v,put⟩ := cls
    rw [sp] at put
    have disjoint : ∀ k b, ∀ n j : Fin 8,
        (address k b + BitVec.ofNat 64 n.val).toNat % BackingStore.pageSize ≠
        ((address k (!b)).toNat + j.val) % BackingStore.pageSize := by
      intro k b
      cases k <;> cases b <;> decide +kernel
    exact fun j => taskByte_word_apart v put (fun n => disjoint c second n j)

theorem stored {s u tid p i es} (c : LimitCall) (second : Bool) (path : PathState s tid)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = c.storePc second) (step : Engine.step P s (.run i) = .next u es) :
    taskBytes u tid (address c second).toNat (leBytes 8 (word c s).toNat) ∧
      u.regValue .rax = s.regValue .rax := by
  have frame := stored_frame c second path held ref pc step
  exact ⟨frame.1,frame.2.1⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec.LimitWords
