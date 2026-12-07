import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Registry

namespace ProvableZdr.Llama2c.Musl.Stdio

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- An existing pure registry contract identifies an actual return. Its
prefix bound then bounds the steps up to that same return. -/
theorem within_of_registry {img : Image KernelData} {name : Sym} {S : FnSpec KernelData} {B : S.Ctx → Nat}
    (contract : Satisfies img name S) (bound : PureCallBound img name S B) :
    SatisfiesWithin img name S B := by
  intro c args m pre
  obtain ⟨t,o,entered,exec,post⟩ := contract c args m pre
  obtain ⟨u,reaches,done_⟩ := Semantics.exec_iff.mp exec.instr
  obtain ⟨n,steps⟩ := StepsN.of_reaches reaches
  exact ⟨t,o,entered,⟨n,u,bound c args m pre t entered n u steps,steps,done_⟩,post⟩

set_option maxRecDepth 8192 in
theorem aio_within : SatisfiesWithin image "__aio_close" Musl.aioCloseSpec (fun _ => 2) :=
  within_of_registry Img.__aio_close_satisfies (Musl.aioClose_bounded image place___aio_close
    (Image.ofList_entry namesNodup (i := 107) rfl))

set_option Elab.async false in
run_cmd do
  Registry.Replay.contract
    `LinuxUserProofs.Musl.syscallRet_bounded `ProvableZdr.Llama2c.Musl.Stdio.RegistryProof.syscallRetBound
    [(`LinuxUserProofs.Musl.SyscallRet.Generated.Fn.__syscall_ret, `ProvableZdr.Llama2c.Img.Fn.__syscall_ret),
     (`LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location, `ProvableZdr.Llama2c.Img.Fn.__errno_location)]

set_option maxRecDepth 8192 in
/-- All raw syscall results, including musl's errno conversion through TLS,
return within the registry's fourteen-instruction budget. -/
theorem syscallRet_within : SatisfiesWithin image "__syscall_ret" (Musl.syscallRetSpec image.code) (fun _ => 14) :=
  within_of_registry Registry.__syscall_ret_satisfies (RegistryProof.syscallRetBound image place___syscall_ret
    place___errno_location (Image.ofList_entry namesNodup (i := 37) rfl) (Image.ofList_entry namesNodup (i := 111) rfl))

private theorem saved_of_musl {u v : Regs} (kept : RegistersPreserved Musl.calleeSaved u v) :
    CalleeSavedKept u v := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg (Value.get 64) (kept 3 (by decide))
  · exact congrArg (Value.get 64) (kept 5 (by decide))
  · exact congrArg (Value.get 64) (kept 12 (by decide))
  · exact congrArg (Value.get 64) (kept 13 (by decide))
  · exact congrArg (Value.get 64) (kept 14 (by decide))
  · exact congrArg (Value.get 64) (kept 15 (by decide))
  · exact savedControls_of_eq (congrArg (Value.get 64) (kept 53 (by decide)))
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32))
        (kept 39 (by decide)))

theorem aio_kept {u v : Regs} (unchanged : RegistersKeptBut [0,4] u v) : CalleeSavedKept u v := by
  have disjoint : ∀ i ∈ Musl.calleeSaved, i.val ∉ [0,4] := by decide +kernel
  exact saved_of_musl (fun i hi => unchanged i (disjoint i hi))

theorem errno_ready_of_slots {u v : Regs} {m : KernelData}
    (h : Musl.SyscallRetErrorOk image.code (v,m)) (sp : word u 4 = word v 4) (fs : word u 53 = word v 53) :
    Musl.SyscallRetErrorOk image.code (u,m) := by
  obtain ⟨codeLow,saved,link,base,slot,savedApart,linkApart,slotApart⟩ := h
  unfold word at sp fs
  constructor <;> first | assumption | (simp only [sp,fs]; assumption)

noncomputable def errnoWrites (c : Call) : List Range :=
  [(c.rsp-16,8),(c.rsp-32,8),(Musl.errnoSlot c.mem (word c.args 53),4)]

/-- The registry specifies both the complete backing store on error and which
kernel fields change. Together these give the byte and physical-cell frame
needed to preserve other FILE objects. -/
theorem syscallRet_post (c : Call) {o} (post : (Musl.syscallRetSpec image.code).post (c.args,c.mem) o) :
    c.Returns o ∧
    word o.values 0 = (if Musl.ErrorResult (word c.args 7) then -1 else word c.args 7) ∧
    KeptBytes c.mem o.store (errnoWrites c) ∧
    (Musl.ErrorResult (word c.args 7) →
      memLoad o.store (Musl.errnoSlot c.mem (word c.args 53)) 32 = (-(word c.args 7)).setWidth 32) ∧
    (¬Musl.ErrorResult (word c.args 7) → o.store = c.mem) := by
  obtain ⟨stack,kept,tag,bad,good⟩ := post
  have ret : c.Returns o := ⟨tag, by unfold word; rw [stack]; rfl, saved_of_musl kept⟩
  refine ⟨ret,?_,?_,fun h => (bad h).2.1,fun h => (good h).2⟩
  · split <;> rename_i branch
    · unfold word; rw [(bad branch).1]; rfl
    · unfold word; rw [(good branch).1]; rfl
  · by_cases h : Musl.ErrorResult (word c.args 7)
    · obtain ⟨_,_,⟨link,data⟩,apart⟩ := bad h
      let a := memStore c.mem (c.rsp-16) (word c.args 7)
      let b := memStore a (c.rsp-32) link
      let slot := Musl.errnoSlot c.mem (word c.args 53)
      let d := memStore b slot (-(word c.args 7).setWidth 32)
      have first : KeptBytes c.mem a [(c.rsp-16,8)] := KeptBytes.store c.mem _ (word c.args 7)
      have next : KeptBytes a b [(c.rsp-32,8)] := KeptBytes.store a _ link
      have last : KeptBytes b d [(slot,4)] := KeptBytes.store b _ (-(word c.args 7).setWidth 32)
      have footprint := (first.trans next).trans last
      have eq : o.store = d := by
        obtain ⟨backing,mem⟩ := apart.1
        change o.store.backing = d.backing at data
        calc
          o.store = {c.mem with backing := o.store.backing} := by rw [mem]
          _ = {c.mem with backing := d.backing} := congrArg (fun k => {c.mem with backing := k}) data
          _ = d := by obtain ⟨_,memD⟩ := footprint.1; rw [memD]
      rw [eq]
      exact footprint
    · rw [(good h).2]
      exact KeptBytes.refl _ _

end ProvableZdr.Llama2c.Musl.Stdio
