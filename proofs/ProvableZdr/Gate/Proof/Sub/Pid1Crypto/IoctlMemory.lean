import ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyStorage
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1

/-! # Physical memory preserved by the attestation ioctl -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire
open Sub.HandlerWalks Receive

private theorem copy_output {h s w} (inv : Invariant installed h s w)
    {k : KernelData} {t : Task} {sp : AddressSpace} (ready : BssSpaceReady k)
    (current : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (original : s.external.space? ⟨0⟩ = some sp) (cursor : k.backing.nextPage = s.external.backing.nextPage)
    (addr : BitVec 64) (bytes : List UInt8) (check : Bool) (answers : List Answer)
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + bytes.length ≤ 0x554728) :
    AttestPacketResult (fun _ c => ∃ b : BackingStore, b.nextPage = k.backing.nextPage ∧
      ∃ rest, c = ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩ ∧ CopyMemory k c.kernel)
      ((writeUserBytes addr bytes check).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  have packets := attest_output_answers inv current vm original cursor addr bytes check answers lo hi
  generalize result : (writeUserBytes addr bytes check).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩ = out at packets ⊢
  cases packets with
  | refused err stable => exact .refused err stable
  | accepted ok last good =>
    obtain ⟨b,pages,rest,eq⟩ := good
    refine .accepted _ _ ⟨b,pages,rest,eq,?_⟩
    rcases ForkHistory.writeUserBytes_effect result with ⟨_,same⟩ | ⟨n,bound,copied,_⟩
    · rw [same]; exact .same rfl rfl rfl
    · apply CopyMemory.copy ready _ copied
      intro i small
      simp only [List.length_take] at small
      unfold Pid1BssAddress
      omega

private theorem output_ready {k : KernelData} (ready : BssSpaceReady k) (request : List UInt8)
    (b : BackingStore) (pages : b.nextPage = k.backing.nextPage) :
    BssSpaceReady {k with drivers.nsmRequests := k.drivers.nsmRequests.push request, backing := b} := by
  obtain ⟨sp,found,maps,unique⟩ := ready.space
  refine ⟨ready.cur,ready.task,sp,found,?_,unique⟩
  intro x span
  obtain ⟨mp,p,atMap,back,kind,perm,allocated⟩ := maps x span
  exact ⟨mp,p,atMap,back,kind,perm,pages ▸ allocated⟩

local macro "responseBody" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers `ProvableZdr.Gate.Contracts.Wire.responseBody)

local macro "unfold_response" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
    `ProvableZdr.Gate.Contracts.Wire.responseBody)
  `(tactic| unfold $n:ident)

private theorem response_memory {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (request response : List UInt8) (answers : List Answer) (small : response.length ≤ 12288) :
    let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
    AttestPacketResult (fun _ c => CopyMemory s.external c.kernel)
      ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
  let raw := attestRawHeader.take (3*wordSize) ++ littleEndianBytes response.length wordSize
  let post := fun (_ : BitVec 64) (c : Context) => CopyMemory s.external c.kernel
  have ready := BssSpaceReady.of_inv inv selected
  have logged : CopyMemory s.external k := .same rfl rfl rfl
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  obtain ⟨_,_,_,sp,_,vm,_,_⟩ := inv.endpoint.refined.machine.images.source
  have space : s.external.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace t task) ▸ vm
  have current : s.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,task]
  have len : raw.length = 32 := by simp [raw,attestRawHeader,littleEndianBytes,wordSize]
  have header (b : BackingStore) (pages : b.nextPage = k.backing.nextPage) (rest : List Answer)
      (before : CopyMemory s.external {k with backing := b}) :
      AttestPacketResult post ((do
        let ok ← writeUserBytes 0x447a50 raw
        return if ok then 0 else Errno.EFAULT.result : SysM (BitVec 64)).run
          ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩) := by
    rw [StateT.run_bind]
    apply (copy_output (k := {k with backing := b}) inv (output_ready ready request b pages) current space vm
      pages 0x447a50 raw false rest (by decide) (by rw [len]; decide)).bind
    rintro ok c ⟨back,_,tail,rfl,mem⟩
    exact .accepted _ _ (before.trans mem)
  change AttestPacketResult post ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩)
  unfold_response
  by_cases empty : response.isEmpty = true
  · simpa only [empty,ite_false,ite_true] using header k.backing rfl answers logged
  · have fits : 0x44e040 + response.length ≤ 0x554728 := by omega
    simp only [Bool.eq_false_iff.mpr empty,Bool.false_eq_true,ite_false,StateT.run_bind]
    apply (copy_output (k := k) inv (output_ready ready request _ rfl) current space vm rfl
      0x44e040 response true answers (by decide) fits).bind
    rintro ok c ⟨b,pages,rest,rfl,memory⟩
    cases ok
    · exact .accepted _ _ (logged.trans memory)
    · exact header b pages rest (logged.trans memory)

set_option maxRecDepth 8192 in
/-- Both input copies are read-only. The two possible output copies use the
measured response and header intervals, including on a short copy. -/
theorem attest_driver_memory {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (request : List UInt8) (answers : List Answer)
    (header : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (read : ∀ rest, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) :
    AttestPacketResult (fun _ c => CopyMemory s.external c.kernel)
      ((Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) := by
  have cap : min Nsm.responseMax (littleEndianAt attestRawHeader (3*wordSize) wordSize) = 12288 := by
    decide +kernel
  have dst : BitVec.ofNat 64 (littleEndianAt attestRawHeader (2*wordSize) wordSize) = 0x44e040 := by
    decide +kernel
  unfold Nsm.ioctl
  rw [ite_eq_right (by decide),ite_eq_right (by decide),StateT.run_bind]
  apply (attest_input_answers inv selected true attestRawHeader (fun rest => ioctl_raw_header_read inv selected header rest _) answers).bind
  rintro input c ⟨absent | present,rest,rfl⟩
  · subst input
    exact .accepted _ _ (.same rfl rfl rfl)
  · subst input
    dsimp only
    rw [ite_eq_right (by decide),StateT.run_bind]
    apply (attest_input_answers inv selected false request read rest).bind
    rintro payload c ⟨absent | present,remaining,rfl⟩
    · subst payload
      exact .accepted _ _ (.same rfl rfl rfl)
    · subst payload
      cases remaining with
      | nil => exact .refused .missing (by intro _ _ _ _ eq; cases eq)
      | cons a tail =>
        cases a with
        | yield | interrupt | ok | flag _ | value _ => exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        | bytes response =>
          simp only [modifyKernel,setKernel,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_set,
            StateT.run_modify,Nsm.Choice.read,readAnswer,StateT.run_pure]
          by_cases fits : response.length ≤ min Nsm.responseMax (littleEndianAt attestRawHeader (3*wordSize) wordSize)
          · simp only [dif_pos fits,dst]
            exact response_memory inv selected request response tail (by omega)
          · simp only [dif_neg fits]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        | error err =>
          simp only [modifyKernel,setKernel,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_set,
            StateT.run_modify,Nsm.Choice.read,readAnswer,StateT.run_pure]
          by_cases allowed : err ∈ Nsm.failureErrnos
          · simp only [dif_pos allowed]
            exact .accepted _ _ (.same rfl rfl rfl)
          · simp only [dif_neg allowed]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)

end ProvableZdr.Gate.Proof.Pid1Crypto
