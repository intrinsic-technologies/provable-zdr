import ProvableZdr.Gate.Contracts.Wire.AttestOutputCopy
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.Poll

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A classified packet can only return an input refusal independent of stack
growth, or an accepted Linux result with a specified context. -/
inductive AttestPacketResult {α : Type} (post : α → Context → Prop) : Except Stop (α × Context) → Prop where
  | refused (e : ReplyError) (stable : VM.NotGrowth e) : AttestPacketResult post (.error (.input e))
  | accepted (v : α) (c : Context) (valid : post v c) : AttestPacketResult post (.ok (v,c))

theorem AttestPacketResult.bind {α β} {x : Except Stop (α × Context)}
    {p : α → Context → Prop} {q : β → Context → Prop} {f : α × Context → Except Stop (β × Context)}
    (hx : AttestPacketResult p x) (next : ∀ v c, p v c → AttestPacketResult q (f (v,c))) :
    AttestPacketResult q (x >>= f) := by
  cases hx with
  | refused e stable => exact .refused e stable
  | accepted v c valid => exact next v c valid

/-- In either resident ioctl input buffer, every answer sequence either
refuses, returns EFAULT, or reads the same bytes as a success answer. -/
theorem attest_input_answers {h s w} (inv : Invariant installed h s w)
    (selected : s.external.current = some pid1) (header : Bool) (bytes : List UInt8)
    (success : ∀ rest, (readUserBytes (if header then 0x447a50 else 0x447bb0) (if header then 32 else 143)).run
      ⟨s.external,.ok :: rest,[],some [],Engine.cpuInfo P⟩ =
        .ok (some bytes,⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)) (answers : List Answer) :
    AttestPacketResult (fun v c => (v = none ∨ v = some bytes) ∧
      ∃ rest, c = ⟨s.external,rest,[],some [],Engine.cpuInfo P⟩)
      ((readUserBytes (if header then 0x447a50 else 0x447bb0) (if header then 32 else 143)).run
        ⟨s.external,answers,[],some [],Engine.cpuInfo P⟩) := by
  let addr : BitVec 64 := if header then 0x447a50 else 0x447bb0
  let n : Nat := if header then 32 else 143
  obtain ⟨sp,base,full⟩ := bss_scalar_page (a := addr.toNat) (n := n) inv.endpoint.refined.machine.images
    (by cases header <;> decide) (by cases header <;> decide) (by cases header <;> decide)
    (by cases header <;> decide) (by cases header <;> decide)
  obtain ⟨t,task,_⟩ := inv.endpoint.pid1Process.task
  have vm : s.external.space? t.space = some sp := (inv.endpoint.refined.machine.images.taskSpace t task) ▸ base
  have current : s.external.currentSpace? = some sp := by simp [KernelData.currentSpace?,KernelData.currentTask?,selected,task,vm]
  change AttestPacketResult _ ((readUserBytes addr n).run _)
  rcases VM.readUserBytes_answers (growths := some []) (cpu := Engine.cpuInfo P) s.external sp addr n answers
    current (VM.AccessOk.of_full current full) with ⟨err,bad,ran⟩ | ⟨rest,_,ran⟩ | ⟨rest,bs,source,ran⟩
  · rw [ran]
    rcases bad with rfl | rfl <;> exact .refused _ (by intro _ _ _ _ eq; cases eq)
  · rw [ran]; exact .accepted _ _ ⟨.inl rfl,_,rfl⟩
  · rcases source with ⟨rfl,_,_⟩ | ⟨zero,_⟩
    · rw [success rest] at ran ⊢
      exact .accepted _ _ ⟨.inr rfl,_,rfl⟩
    · exact (show n ≠ 0 by cases header <;> decide) zero |>.elim

/-- All accepted output-copy packets on the measured BSS change only
backing bytes and preserve the allocation cursor. A short count may
consume a fault answer. No refused packet requests stack growth. -/
theorem attest_output_answers {h s w} (inv : Invariant installed h s w)
    {k : KernelData} {t : Task} {sp : AddressSpace}
    (current : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (original : s.external.space? ⟨0⟩ = some sp) (cursor : k.backing.nextPage = s.external.backing.nextPage)
    (addr : BitVec 64) (bytes : List UInt8) (check : Bool) (answers : List Answer)
    (low : 0x408000 ≤ addr.toNat) (high : addr.toNat + bytes.length ≤ 0x554728) :
    AttestPacketResult (fun _ c => ∃ b : BackingStore, b.nextPage = k.backing.nextPage ∧
      ∃ rest, c = ⟨{k with backing := b},rest,[],some [],Engine.cpuInfo P⟩)
      ((writeUserBytes addr bytes check).run ⟨k,answers,[],some [],Engine.cpuInfo P⟩) := by
  cases answers with
  | nil => exact .refused .missing (by intro _ _ _ _ eq; cases eq)
  | cons a rest =>
    cases a <;> try exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
    rename_i count
    let ctx : Context := ⟨k,rest,[],some [],Engine.cpuInfo P⟩
    have space : k.currentSpace? = some sp := by simp [KernelData.currentSpace?,current,vm]
    obtain ⟨_,_,_,full⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Wire.AttestOutputCopy ProvableZdr.Gate.Contracts.Wire.bss_copy_witness)
        inv current vm original cursor addr bytes low high
    obtain ⟨b,pages,copy,_⟩ :=
      (privconst% ProvableZdr.Gate.Contracts.Wire.AttestOutputCopy ProvableZdr.Gate.Contracts.Wire.bss_copy_witness)
        inv current vm original cursor addr (bytes.take count) low (by simp only [List.length_take]; omega)
    have access : (checkUserAccess .write addr.toNat bytes.length).run ctx = .ok ((),ctx) :=
      VM.checkUserAccess_run _ _ _ _ _ _ space full
    have active : getAddressSpace.run ctx = .ok (sp,ctx) := by
      simp [getAddressSpace,ctx,StateT.run_bind,space]; rfl
    have near : addr.toNat ≤ Syscalls.Memory.Range.taskSize := by change _ ≤ 2^47-4096; omega
    have room : bytes.length ≤ Syscalls.Memory.Range.taskSize-addr.toNat := by change _ ≤ (2^47-4096)-_; omega
    have range := Bool.and_eq_true_iff.mpr ⟨decide_eq_true near,decide_eq_true room⟩
    change AddressSpace.isUserRange addr.toNat bytes.length = true at range
    change AttestPacketResult _ ((writeUserBytesWithCount addr bytes count check).run ctx)
    have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
    cases check <;> simp [writeUserBytesWithCount,writeUserBytesEnd,StateT.run_bind,okBind,near,Nat.not_lt.mpr near,
      range,Nat.min_eq_left room,access,active,show ctx.kernel = k from rfl,copy,full]
    all_goals
      split
      · exact .refused .invalid (by intro _ _ _ _ eq; cases eq)
      · have fault := VM.checkShortCopyFault_run (growths := some []) (cpu := Engine.cpuInfo P) count bytes.length k rest []
        change (checkShortCopyFault count bytes.length).run ctx = _ at fault
        first | rw [StateT.run_bind, fault] | simp only [StateT.run_bind, fault]
        cases code : VM.shortFault count bytes.length rest with
        | error why => exact .refused why (VM.shortFault_notGrowth code)
        | ok tail => exact .accepted _ _ ⟨b,pages,tail,rfl⟩

end ProvableZdr.Gate.Contracts.Wire
