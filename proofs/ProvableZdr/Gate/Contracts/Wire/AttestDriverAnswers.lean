import ProvableZdr.Gate.Contracts.Wire.AttestCopyAnswers

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Whether the kernel returned before copying the request, or recorded one
request and changed only backing bytes on its two output copies. -/
def AttestDriverState (s : KernelState) (request : List UInt8) (c : Context) : Prop :=
  (∃ rest, c = ⟨s.external,rest,[],some [],Engine.cpuInfo P⟩) ∨
  ∃ b : BackingStore, ∃ rest, c = ⟨{s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request,backing := b},
    rest,[],some [],Engine.cpuInfo P⟩

/-- `Nsm.ioctl` after a response that fits the 12288-byte buffer (`Nsm.Choice.read` refuses a longer
one). -/
private def responseBody (response : List UInt8) : SysM (BitVec 64) := do
  unless response.isEmpty do
    unless ← writeUserBytes 0x44e040 response (checkFullRange := true) do return Errno.EFAULT.result
  let raw := attestRawHeader.take (3*wordSize) ++ littleEndianBytes response.length wordSize
  return if ← writeUserBytes 0x447a50 raw then 0 else Errno.EFAULT.result

private theorem response_answers {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (request response : List UInt8) (answers : List Answer) (small : response.length ≤ 12288) :
    let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
    AttestPacketResult (fun _ c => AttestDriverState s request c)
      ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
  let raw := attestRawHeader.take (3*wordSize) ++ littleEndianBytes response.length wordSize
  let post := fun (_ : BitVec 64) c => AttestDriverState s request c
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  obtain ⟨_,_,_,sp,_,vm,_,_⟩ := inv.endpoint.refined.machine.images.source
  have space : s.external.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace t task) ▸ vm
  have current : s.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,task]
  have len : raw.length = 32 := by simp [raw,attestRawHeader,littleEndianBytes,wordSize]
  have header (b : BackingStore) (pages : b.nextPage = k.backing.nextPage) (rest : List Answer) :
      AttestPacketResult post ((do
        let ok ← writeUserBytes 0x447a50 raw
        return if ok then 0 else Errno.EFAULT.result : SysM (BitVec 64)).run
          ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩) := by
    rw [StateT.run_bind]
    apply (attest_output_answers (k := {k with backing := b}) inv current space vm pages 0x447a50 raw false rest
      (by decide) (by rw [len]; decide)).bind
    rintro ok c ⟨back,_,tail,rfl⟩
    exact .accepted _ _ (.inr ⟨back,tail,rfl⟩)
  change AttestPacketResult post ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩)
  by_cases empty : response.isEmpty = true
  · simpa only [responseBody,empty,ite_false,ite_true] using header k.backing rfl answers
  · have fits : 0x44e040 + response.length ≤ 0x554728 := by omega
    simp only [responseBody,Bool.eq_false_iff.mpr empty,Bool.false_eq_true,ite_false,StateT.run_bind]
    apply (attest_output_answers (k := k) inv current space vm rfl 0x44e040 response true answers (by decide) fits).bind
    rintro ok c ⟨b,pages,rest,rfl⟩
    cases ok
    · exact .accepted _ _ (.inr ⟨b,rest,rfl⟩)
    · exact header b pages rest

set_option maxRecDepth 8192 in
/-- Every NSM packet at the measured buffers either refuses its input,
returns before submission, or appends the request and writes only backing. -/
theorem attest_driver_answers {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (request : List UInt8) (answers : List Answer)
    (header : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (read : ∀ rest, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) :
    AttestPacketResult (fun _ c => AttestDriverState s request c)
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
    exact .accepted _ _ (.inl ⟨rest,rfl⟩)
  · subst input
    dsimp only
    rw [ite_eq_right (by decide),StateT.run_bind]
    apply (attest_input_answers inv selected false request read rest).bind
    rintro payload c ⟨absent | present,remaining,rfl⟩
    · subst payload
      exact .accepted _ _ (.inl ⟨remaining,rfl⟩)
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
            exact response_answers inv selected request response tail (by omega)
          · simp only [dif_neg fits]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        | error err =>
          simp only [modifyKernel,setKernel,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_set,
            StateT.run_modify,Nsm.Choice.read,readAnswer,StateT.run_pure]
          by_cases allowed : err ∈ Nsm.failureErrnos
          · simp only [dif_pos allowed]
            exact .accepted _ _ (.inr ⟨s.external.backing,tail,rfl⟩)
          · simp only [dif_neg allowed]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)

end ProvableZdr.Gate.Contracts.Wire
