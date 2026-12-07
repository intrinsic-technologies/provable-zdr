import ProvableZdr.Gate.Proof.Sub.KfFields.PrlimitSet
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame
import ProvableZdr.Gate.Contracts.Wire.Memory

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk

/-- A non-null input to a successful prlimit had a full native read before the call changed a limit. -/
private theorem input_read {ctx last : Context} {args : Prlimit64.Arguments} {t sp}
    (caller : ctx.kernel.currentTask? = some t) (space : ctx.kernel.currentSpace? = some sp)
    (input : args.newLimit ≠ 0) (ran : (Prlimit64.execute args).run ctx = .ok (0,last)) :
    AddressSpace.isUserRange args.newLimit.toNat Prlimit64.pairSize = true ∧
      ∃ bs, sp.readBytes ctx.kernel.backing args.newLimit.toNat Prlimit64.pairSize = some bs := by
  unfold Prlimit64.execute at ran
  simp only [bne_iff_ne,ite_eq_left input] at ran
  obtain ⟨_,c,access,ran⟩ := run_bind_ok ran
  have same : c.kernel = ctx.kernel := Walk.Reads.access _ _ _ access
  have ran := Transfers.run_get_bind ran
  obtain ⟨task,c1,got,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,hit⟩ := run_getCurrentTask got
  cases Option.some.inj (hit.symm.trans (same ▸ caller))
  obtain ⟨vm,c2,gotSpace,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,vmHit⟩ := ExecIsolation.run_getAddressSpace gotSpace
  cases Option.some.inj (vmHit.symm.trans (same ▸ space))
  obtain ⟨tid,c3,gotTid,ran⟩ := run_bind_ok ran
  obtain ⟨rfl,_⟩ := run_getCurrent gotTid
  obtain ⟨choice,c4,_,ran⟩ := run_bind_ok ran
  have nz : (args.newLimit == 0) = false := beq_false_of_ne input
  have impossible {c : Context} {err : Errno} (returned : (pure err.result : SysM (BitVec 64)).run c = .ok (0,last)) : False :=
    ForkHistory.errno_result_ne_zero err (Prod.mk.inj (Except.ok.inj returned)).1
  apply Classical.byContradiction
  intro bad
  have absent : (if AddressSpace.isUserRange args.newLimit.toNat Prlimit64.pairSize then
        (sp.readBytes ctx.kernel.backing args.newLimit.toNat Prlimit64.pairSize).map (some ∘ Prlimit64.decode)
      else none) = none := by
    split
    · rename_i range
      cases read : sp.readBytes ctx.kernel.backing args.newLimit.toNat Prlimit64.pairSize with
      | none => rfl
      | some bs => exact (bad ⟨range,bs,read⟩).elim
    · rfl
  cases choice <;> simp only [same,nz,Bool.false_eq_true,↓reduceIte,absent] at ran
  all_goals repeat' first | exact impossible ran | split at ran

/-- Compare the trace's memory observation to a successful syscall read of the same address space. -/
private theorem observed_bytes {s : KernelState} {tid t sp a n bs} {observed : ByteArray}
    (row : s.external.task? tid = some t) (vm : s.external.space? t.space = some sp)
    (recorded : memory s tid a n = some observed) (read : sp.readBytes s.external.backing a n = some bs) :
    bs = observed.data.toList := by
  by_cases full : (sp.readPrefix s.external.backing .read a n).bytes.length = n
  · have same : octets (sp.readPrefix s.external.backing .read a n).bytes = observed := by
      simpa [memory,row,vm,full,guard,Bind.bind,Option.bind,pure] using recorded
    have raw := (privconst% ProvableZdr.Gate.Contracts.Wire.Memory ProvableZdr.Gate.Contracts.Wire.full_prefix) sp s.external.backing a n full
    have actual : (List.range n).map (fun i => sp.readByte s.external.backing (a+i)) = bs := by
      by_cases available : sp.accessiblePrefix s.external.backing .read a n = n
      · simpa [AddressSpace.readBytes,available,guard,pure,Bind.bind,Option.bind] using read
      · simp [AddressSpace.readBytes,available,guard,pure,Bind.bind,Option.bind,failure,Alternative.failure] at read
    rw [← same,← actual,← raw]
    simp [octets]
  · simp [memory,row,vm,full,guard,pure,Bind.bind,Option.bind,failure,Alternative.failure] at recorded

set_option maxHeartbeats 1400000 in
/-- An observed zero-result raw dispatch installs the pair read by the trace in the selected process.
The new and old pointers are the gate wrapper's input-only prlimit operands. -/
theorem dispatch_observed {s : KernelState} {tid raw answers cpu r} {t : Task} {observed : ByteArray}
    (selected : s.external.current = some tid) (row : s.external.task? tid = some t)
    (self : (Prlimit64.Arguments.decode raw).pid = 0) (input : raw.arg3 ≠ 0) (output : raw.arg4 = 0)
    (access : VM.AccessOk s.external .read raw.arg3.toNat Prlimit64.pairSize)
    (recorded : memory s tid raw.arg3.toNat Prlimit64.pairSize = some observed)
    (ran : Syscalls.execute s.external 302 raw answers cpu = .ok r) (zero : r.outcome = .returns 0) :
    r.kernel.processes = (s.external.modifyProcess t.process fun p =>
      {p with limits := p.limits.insert (Prlimit64.Arguments.decode raw).resource.toNat (Prlimit64.decode observed.data.toList)}).processes := by
  let args := Prlimit64.Arguments.decode raw
  have current : s.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,row]
  cases vm : s.external.space? t.space with
  | none => simp [memory,row,vm] at recorded
  | some sp =>
    have space : s.external.currentSpace? = some sp := by simp [KernelData.currentSpace?,current,vm]
    have which : catalog.lookup 302 = some (Handler.returning fun a => growingStacks (Prlimit64.execute (.decode a))) := rfl
    obtain ⟨v,last,_,post,body,out,sweep,result⟩ := Files.dispatch_return which ran
    obtain rfl : v = 0 := Outcome.returns.inj (out.symm.trans zero)
    obtain ⟨mid,first,eq⟩ := Extra.ChildTrack.limit_first_pass args output (fun _ => access) rfl body
    let c : Context := {kernel := s.external,answers,cpu,failedGrowths := some []}
    have first' : (Prlimit64.execute args).run c = .ok (0,mid) := first
    obtain ⟨range,bs,read⟩ := input_read (ctx := c) (args := args) current space input first'
    change sp.readBytes s.external.backing raw.arg3.toNat Prlimit64.pairSize = some bs at read
    have bytes := observed_bytes row vm recorded read
    have pair : (sp.readBytes s.external.backing raw.arg3.toNat Prlimit64.pairSize).map Prlimit64.decode =
        some (Prlimit64.decode observed.data.toList) := by rw [read,Option.map_some,bytes]
    have installed := @prlimit_zero c mid args t sp (Prlimit64.decode observed.data.toList)
      current space self input output range pair first'
    rw [result,Files.driver_processes sweep,eq,installed]

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
