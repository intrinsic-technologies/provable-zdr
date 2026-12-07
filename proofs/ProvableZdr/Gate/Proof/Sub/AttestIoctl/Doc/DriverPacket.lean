import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CopyPacket
import ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
import ProvableZdr.Gate.Contracts.Wire.AttestIoctlCopies

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

def replyHeader (response : List UInt8) : List UInt8 :=
  attestRawHeader.take (3*wordSize) ++ littleEndianBytes response.length wordSize

theorem replyHeader_length (response : List UInt8) : (replyHeader response).length = 32 := by
  simp [replyHeader,attestRawHeader,littleEndianBytes,wordSize]

/-- The driver skips the response write for an empty response, then writes the updated header. -/
def ResponseCopies (sp : AddressSpace) (old final : BackingStore) (response : List UInt8) : Prop :=
  ∃ mid, ((response = [] ∧ mid = old) ∨ sp.writeBytes old 0x44e040 response = some mid) ∧
    sp.writeBytes mid 0x447a50 (replyHeader response) = some final

private def counts (response : List UInt8) : List Answer :=
  (if response.isEmpty then [] else [.value response.length]) ++ [.value 32]

local macro "responseBody" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers `ProvableZdr.Gate.Contracts.Wire.responseBody)

local macro "unfold_response" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
    `ProvableZdr.Gate.Contracts.Wire.responseBody)
  `(tactic| unfold $n:ident)

private theorem response_zero {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) {sp : AddressSpace} (vm : s.external.space? ⟨0⟩ = some sp)
    (request response : List UInt8) (answers : List Answer) (small : response.length ≤ 12288) :
    let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
    AttestPacketResult (fun v c => v = 0 → response.length ≤ 12288 ∧ answers = counts response ++ c.answers ∧
      ∃ b, c.kernel = {k with backing := b} ∧ ResponseCopies sp k.backing b response)
      ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
  let raw := replyHeader response
  let post := fun (v : BitVec 64) (c : Context) => v = 0 → response.length ≤ 12288 ∧
    answers = counts response ++ c.answers ∧
    ∃ b, c.kernel = {k with backing := b} ∧ ResponseCopies sp k.backing b response
  obtain ⟨t,found,_⟩ := inv.endpoint.pid1Process.task
  have space : s.external.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace _ found) ▸ vm
  have cur : s.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,found]
  have len : raw.length = 32 := replyHeader_length response
  change AttestPacketResult post ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩)
  unfold_response
  have header (b : BackingStore) (pages : b.nextPage = k.backing.nextPage) (rest : List Answer)
      (start : answers = (if response.isEmpty then [] else [.value response.length]) ++ rest)
      (body : (response = [] ∧ b = k.backing) ∨ sp.writeBytes k.backing 0x44e040 response = some b) :
      AttestPacketResult post ((do
        let ok ← writeUserBytes 0x447a50 raw
        return if ok then 0 else Errno.EFAULT.result : SysM (BitVec 64)).run
          ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩) := by
    rw [StateT.run_bind]
    apply (outputPacket (k := {k with backing := b}) inv cur space vm pages 0x447a50 raw false rest
      (by decide) (by rw [len]; decide)).bind
    rintro ok c ⟨back,_,tail,rfl,copy⟩
    cases ok with
    | false => exact .accepted _ _ (fun bad => (by decide : Errno.EFAULT.result ≠ 0) bad |>.elim)
    | true =>
      obtain ⟨count,wrote⟩ := copy rfl
      rw [len] at count
      refine .accepted _ _ (fun _ => ⟨small,?_,back,rfl,b,body,wrote⟩)
      simp only [counts,List.append_assoc,List.singleton_append]
      exact start.trans (congrArg _ count)
  by_cases empty : response.isEmpty = true
  · have eq : response = [] := List.isEmpty_iff.mp empty
    simpa only [raw,replyHeader,k,empty,ite_false,ite_true] using
      header k.backing rfl answers (by simp [empty]) (.inl ⟨eq,rfl⟩)
  · simp only [Bool.eq_false_iff.mpr empty,Bool.false_eq_true,ite_false,StateT.run_bind]
    apply (outputPacket (k := k) inv cur space vm rfl 0x44e040 response true answers
      (by decide) (by change 0x44e040 + _ ≤ _; omega)).bind
    rintro ok c ⟨b,pages,rest,rfl,copy⟩
    cases ok with
    | false => exact .accepted _ _ (fun bad => (by decide : Errno.EFAULT.result ≠ 0) bad |>.elim)
    | true =>
      obtain ⟨packet,wrote⟩ := copy rfl
      exact header b pages rest (by simpa [empty] using packet) (.inr wrote)

private theorem packet_imp {α : Type} {p q : α → Context → Prop} {out}
    (result : AttestPacketResult p out) (imp : ∀ v c, p v c → q v c) : AttestPacketResult q out := by
  cases result with
  | refused e stable => exact .refused e stable
  | accepted v c ok => exact .accepted v c (imp v c ok)

private theorem error_nonzero {err : Errno} (allowed : err ∈ Nsm.failureErrnos) : err.result ≠ 0 := by
  simp only [Nsm.failureErrnos,List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
/-- A zero result fixes all consumed answers, submits the request, and stores the bytes from
the same response packet. Any unused suffix is exposed for the syscall dispatcher. -/
theorem driver_zero {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    {sp : AddressSpace} (vm : s.external.space? ⟨0⟩ = some sp) (request : List UInt8) (answers : List Answer)
    (header : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (read : ∀ rest, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) :
    AttestPacketResult (fun v c => v = 0 → ∃ response b,
      response.length ≤ 12288 ∧ answers = ioctlSuccessAnswers response ++ c.answers ∧
      c.kernel = {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request, backing := b} ∧
      ResponseCopies sp s.external.backing b response)
      ((Nsm.ioctl Nsm.NSM_IOCTL_RAW 0x447a50).run ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) := by
  have cap : min Nsm.responseMax (littleEndianAt attestRawHeader (3*wordSize) wordSize) = 12288 := by
    decide +kernel
  have dst : BitVec.ofNat 64 (littleEndianAt attestRawHeader (2*wordSize) wordSize) = 0x44e040 := by
    decide +kernel
  unfold Nsm.ioctl
  rw [ite_eq_right (by decide),ite_eq_right (by decide),StateT.run_bind]
  apply (inputPacket inv selected true attestRawHeader (fun rest => ioctl_raw_header_read inv selected header rest _) answers).bind
  rintro input c ⟨rest,rfl,absent | ⟨present,rfl⟩⟩
  · subst input
    exact .accepted _ _ (fun bad => (by decide : Errno.EFAULT.result ≠ 0) bad |>.elim)
  · subst input
    dsimp only
    rw [ite_eq_right (by decide),StateT.run_bind]
    apply (inputPacket inv selected false request read rest).bind
    rintro payload c ⟨remaining,rfl,absent | ⟨present,rfl⟩⟩
    · subst payload
      exact .accepted _ _ (fun bad => (by decide : Errno.EFAULT.result ≠ 0) bad |>.elim)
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
            apply packet_imp (response_zero inv selected vm request response tail (cap ▸ fits))
            intro v c ok zero
            obtain ⟨size,count,b,out,copy⟩ := ok zero
            exact ⟨response,b,size,by simp [ioctlSuccessAnswers,count,counts,List.append_assoc],out,copy⟩
          · simp only [dif_neg fits]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        | error err =>
          simp only [modifyKernel,setKernel,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_set,
            StateT.run_modify,Nsm.Choice.read,readAnswer,StateT.run_pure]
          by_cases allowed : err ∈ Nsm.failureErrnos
          · simp only [dif_pos allowed]
            exact .accepted _ _ (fun bad => (error_nonzero allowed bad).elim)
          · simp only [dif_neg allowed]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc
