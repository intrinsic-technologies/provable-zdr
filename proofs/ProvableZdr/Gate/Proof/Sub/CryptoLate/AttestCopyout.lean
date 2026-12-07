import ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Contracts.Wire

/-- A copy may stop before the first write or store an accepted prefix. -/
def BoundedWrite (sp : AddressSpace) (old new : BackingStore) (addr limit : Nat) : Prop :=
  new = old ∨ ∃ bytes : List UInt8, bytes.length ≤ limit ∧ sp.writeBytes old addr bytes = some new

theorem BoundedWrite.weaken {sp old new addr len limit}
    (copy : BoundedWrite sp old new addr len) (fits : len ≤ limit) :
    BoundedWrite sp old new addr limit := by
  rcases copy with same | ⟨bytes,bound,wrote⟩
  · exact .inl same
  · exact .inr ⟨bytes,Nat.le_trans bound fits,wrote⟩

/-- The raw-header copy uses the backing left by the response copy. -/
def ReplyWrites (sp : AddressSpace) (old new : BackingStore) : Prop :=
  ∃ mid, BoundedWrite sp old mid 0x44e040 12288 ∧ BoundedWrite sp mid new 0x447a50 32

private theorem output_write {h s w} (inv : Invariant installed h s w)
    {k : KernelData} {t : Task} {sp : AddressSpace}
    (current : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (original : s.external.space? ⟨0⟩ = some sp) (cursor : k.backing.nextPage = s.external.backing.nextPage)
    (addr : BitVec 64) (bytes : List UInt8) (check : Bool) (answers : List Answer)
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + bytes.length ≤ 0x554728) :
    AttestPacketResult (fun _ c => ∃ b : BackingStore, b.nextPage = k.backing.nextPage ∧
      ∃ rest, c = ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩ ∧
        BoundedWrite sp k.backing b addr.toNat bytes.length)
      ((writeUserBytes addr bytes check).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  have packets := attest_output_answers inv current vm original cursor addr bytes check answers lo hi
  generalize result : (writeUserBytes addr bytes check).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩ = out at packets ⊢
  cases packets with
  | refused err stable => exact .refused err stable
  | accepted ok last good =>
    obtain ⟨b,pages,rest,rfl⟩ := good
    refine .accepted _ _ ⟨b,pages,rest,rfl,?_⟩
    rcases ForkHistory.writeUserBytes_effect result with ⟨_,same⟩ | ⟨n,bound,copied,_⟩
    · exact .inl (congrArg KernelData.backing same)
    · obtain ⟨back,_,copy,_,write⟩ := bss_copy_with_write inv current vm original cursor addr
        (bytes.take n) lo (by simp only [List.length_take]; omega)
      have eq : back = b := congrArg KernelData.backing (Option.some.inj (copy.symm.trans copied))
      exact .inr ⟨bytes.take n,by simp only [List.length_take]; omega,write.trans (congrArg some eq)⟩

local macro "responseBody" : term => pure <| Lean.mkIdent
  (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers `ProvableZdr.Gate.Contracts.Wire.responseBody)

local macro "unfold_response" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `ProvableZdr.Gate.Contracts.Wire.AttestDriverAnswers
    `ProvableZdr.Gate.Contracts.Wire.responseBody)
  `(tactic| unfold $n:ident)

private theorem response_writes {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (sp : AddressSpace) (vm : s.external.space? ⟨0⟩ = some sp)
    (request response : List UInt8) (answers : List Answer) (small : response.length ≤ 12288) :
    let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
    AttestPacketResult (fun _ c => ReplyWrites sp s.external.backing c.kernel.backing)
      ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  let k := {s.external with drivers.nsmRequests := s.external.drivers.nsmRequests.push request}
  let raw := attestRawHeader.take (3*wordSize) ++ littleEndianBytes response.length wordSize
  let post := fun (_ : BitVec 64) (c : Context) => ReplyWrites sp s.external.backing c.kernel.backing
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have space : s.external.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace t task) ▸ vm
  have current : s.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,task]
  have len : raw.length = 32 := by simp [raw,attestRawHeader,littleEndianBytes,wordSize]
  have header (b : BackingStore) (pages : b.nextPage = k.backing.nextPage) (rest : List Answer)
      (before : BoundedWrite sp k.backing b 0x44e040 12288) :
      AttestPacketResult post ((do
        let ok ← writeUserBytes 0x447a50 raw
        return if ok then 0 else Errno.EFAULT.result : SysM (BitVec 64)).run
          ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩) := by
    rw [StateT.run_bind]
    apply (output_write (k := {k with backing := b}) inv current space vm
      pages 0x447a50 raw false rest (by decide) (by rw [len]; decide)).bind
    rintro ok c ⟨back,_,tail,rfl,mem⟩
    exact .accepted _ _ ⟨b,before,by rw [len] at mem; exact mem⟩
  change AttestPacketResult post ((responseBody response).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩)
  unfold_response
  by_cases empty : response.isEmpty = true
  · simpa only [empty,ite_false,ite_true] using header k.backing rfl answers (.inl rfl)
  · have fits : 0x44e040 + response.length ≤ 0x554728 := by omega
    simp only [Bool.eq_false_iff.mpr empty,Bool.false_eq_true,ite_false,StateT.run_bind]
    apply (output_write (k := k) inv current space vm rfl
      0x44e040 response true answers (by decide) fits).bind
    rintro ok c ⟨b,pages,rest,rfl,memory⟩
    have body : BoundedWrite sp k.backing b 0x44e040 12288 := memory.weaken (by omega)
    cases ok
    · exact .accepted _ _ ⟨b,body,Or.inl rfl⟩
    · exact header b pages rest body

set_option maxRecDepth 8192 in
/-- Both input copies are read-only. The two possible output copies use the
measured response and header intervals, including on a short copy. -/
theorem attest_driver_writes {h s w} (inv : Invariant installed h s w) (selected : s.external.current = some pid1)
    (sp : AddressSpace) (vm : s.external.space? ⟨0⟩ = some sp)
    (request : List UInt8) (answers : List Answer)
    (header : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (read : ∀ rest, (readUserBytes 0x447bb0 143).run ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
      .ok (some request,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) :
    AttestPacketResult (fun _ c => ReplyWrites sp s.external.backing c.kernel.backing)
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
    exact .accepted _ _ ⟨_, Or.inl rfl, Or.inl rfl⟩
  · subst input
    dsimp only
    rw [ite_eq_right (by decide),StateT.run_bind]
    apply (attest_input_answers inv selected false request read rest).bind
    rintro payload c ⟨absent | present,remaining,rfl⟩
    · subst payload
      exact .accepted _ _ ⟨_, Or.inl rfl, Or.inl rfl⟩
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
            exact response_writes inv selected sp vm request response tail (by omega)
          · simp only [dif_neg fits]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
        | error err =>
          simp only [modifyKernel,setKernel,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_set,
            StateT.run_modify,Nsm.Choice.read,readAnswer,StateT.run_pure]
          by_cases allowed : err ∈ Nsm.failureErrnos
          · simp only [dif_pos allowed]
            exact .accepted _ _ ⟨_, Or.inl rfl, Or.inl rfl⟩
          · simp only [dif_neg allowed]
            exact .refused .invalid (by intro _ _ _ _ eq; cases eq)

end ProvableZdr.Gate.Proof.Sub.CryptoLate
