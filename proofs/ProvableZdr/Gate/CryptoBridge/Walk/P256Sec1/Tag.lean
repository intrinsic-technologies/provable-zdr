import P256.Proofs.Sec1.Wrapper.Tag
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRestores

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

private def tagAddress {σ} [PhysicalMemory σ] (s : X86.State σ) : BitVec 64 :=
  (AddrMode.sib 4 none 0 .none).addr s 0x101845

private theorem tagAddress_eq {σ} [PhysicalMemory σ] (s : X86.State σ) : tagAddress s = stackPtr s := by
  change stackPtr s + 0 = _
  exact BitVec.add_zero _

private abbrev tagEffect {σ} [PhysicalMemory σ] (site : BitVec 64) :=
  @X86Proofs.cmpM8Imm8Effect σ _ site 4 (.sib 4 none 0 .none) 0

private theorem tagRow {site : BitVec 64} (measured : site = 0x101841 ∨ site = 0x10e670) :
    ∃ row, table.lookup site.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
      row.ramGuard = DataLoadPre site tagAddress 1 ∧
      row.guard = ForAllInputs (DataLoadPre site tagAddress 1) ∧
      row.ramEffect = tagEffect site ∧ row.effect = tagEffect site ∧
      refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15 := by
  have rules {row : LinkedRule CryptoImage.p256.text} (ord : ScalarStore.ordinaryTag row = true) : BodyTable.OrdinaryRules row := by
    unfold ScalarStore.ordinaryTag at ord
    cases eq : row.evidence with
    | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
    | repeated _ _ _ _ _ _ => simp [eq] at ord
  rcases measured with rfl | rfl <;> exact ⟨_, rfl, rules rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : sec1Op.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
theorem sec1_compare_tag {tick live site depth}
    (measured : site = 0x101841 ∨ site = 0x10e670) (fits : depth ≤ Wrapper.sec1.stackBudget)
    (start : StackPush.Located table (Sec1.inside e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live site depth) : Sec1At v (tick+1) (site+4) := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  apply RegisterEffect.AtPC.advance src ⟨start.paired, fun here => (start.position here).1⟩
  intro r p k here i
  obtain ⟨ip,sp⟩ := start.position here
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have rd := start.paired.2 here
  have pc : k.RIP = site := cur.fullCPU.rip.symm.trans ip
  obtain ⟨word,watchWord⟩ := HkdfRows.keyStackWord key v rc ep call valid fp src here sp fits
  obtain ⟨row,found,ordinary,rg,kg,re,ke,free,len⟩ := tagRow measured
  have readable : MemReadable r (tagAddress r) 1 := by
    rw [tagAddress_eq]
    exact ⟨by have := word.low; omega, fun j hj => word.mem j (by omega)⟩
  have watched : ∀ j < 1, v.watch (tagAddress r + BitVec.ofNat 64 j) := by
    rw [tagAddress_eq]
    exact fun j hj => watchWord j (by omega)
  have address {σ τ} [PhysicalMemory σ] [PhysicalMemory τ] {a : X86.State σ} {b : X86.State τ}
      (eq : a.GPR = b.GPR) : tagAddress a = tagAddress b := by
    rw [tagAddress_eq,tagAddress_eq]
    exact congrArg (fun regs => regs[gprIndex 4]) eq
  have addrP := address (cur.smallCPU.regs.trans cur.fullCPU.regs.symm)
  have addrK : tagAddress (attemptState k i.bits) = tagAddress r := address cur.fullCPU.regs.symm
  have sub := (here.rawPermissions fp _ _).1.mp readable
  have lo : (tagAddress r).toNat + 1 ≤ 2^47 := Nat.le_trans readable.low (by decide)
  have access := AesGcm.read_of_watch cur.fullCPU.bytes _ _ lo watched
  have kernel : row.guard (attemptState k i.bits) := by
    rw [kg]
    intro t pf
    letI := Platform.Profile.bindings t
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel t pf
    letI := dataModel t pf
    exact ⟨pc,addrK ▸ lo,addrK ▸ access⟩
  have project {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags live a k)
      (watch : ∀ j < 1, v.watch (tagAddress a + BitVec.ofNat 64 j)) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    apply RegisterEffect.project (action := .write (fun _ => True)) flags i
    · rw [re,ke]
      have mem := cpu.bytes.load (tagAddress a) 8 watch
      have addr : tagAddress (attemptState k i.bits) = tagAddress a := address cpu.regs.symm
      unfold tagEffect X86Proofs.cmpM8Imm8Effect
      change ({ rip := _, flags := some (.ofStatusFlags (cmpSpec (memLoad a.external (tagAddress a) 8) 0)) } : Effect) =
        { rip := _, flags := some (.ofStatusFlags (cmpSpec (memLoad k.external (tagAddress (attemptState k i.bits)) 8) 0)) }
      rw [addr,mem]
    · rw [re]
      exact ⟨_,rfl,fun f _ => by cases f <;> rfl⟩
    · exact fun _ _ => trivial
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src
    (by rw [pc]; exact found) ordinary free len rd.ram rd.shadow rd.kernel i
    (rg ▸ ⟨ip,readable.low,readable.mem⟩)
    (rg ▸ ⟨cur.smallCPU.rip.trans pc,addrP ▸ sub.low,addrP ▸ sub.mem⟩) kernel
    (project cur.fullCPU rd.flags watched) (project cur.smallCPU rd.shadowFlags (addrP ▸ watched))
    (by rw [re]; simp [tagEffect, X86Proofs.cmpM8Imm8Effect]) (by rw [re]; simp [tagEffect, X86Proofs.cmpM8Imm8Effect])
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; rfl)⟩

include v rc ep call machine valid fp src in
/-- The decoder return carries no flags. The comparison of its written tag
establishes the flags used by the following conditional branch. -/
theorem sec1_tag_branch {tick s live} {flag : Bool} (base : Sec1At v tick 0x10183c live)
    (path : Advances (returnBoundary initial) tick initial s) (st : ReturnState initial s)
    (tag : memLoad s.external (stackPtr initial - 232) 64 = if flag then 0 else 1)
    (ip : s.RIP = 0x10183c) :
    ∃ t, Advances (returnBoundary initial) (tick+3) initial t ∧ ReturnState initial t ∧
      t.RIP = (if flag then 0x10184b else 0x1018d8) ∧
      Sec1At v (tick+3) (if flag then 0x10184b else 0x1018d8) := by
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  obtain ⟨t,three,stT,ipT,_,_⟩ := tag_branch st (stackOfValid .sec1 valid)
    (outer_boundary valid.choose_spec machine.2 machine.1) ip tag
  have first : Sec1At v (tick+1) 0x101841 live := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  have before : StackPush.Located table (Sec1.inside e) _ _ _ _ _ tick live 0x10183c 232 :=
    ⟨base.paired, fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      exact ⟨ip,st.rsp⟩⟩
  have hereSP := first.withStack src before ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩
  have cmp := sec1_compare_tag v rc ep call machine valid fp src (.inl rfl) (by decide) hereSP
  have toT := path.trans three
  exact ⟨t,toT,stT,ipT,cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x8d) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨t,toT,ipT⟩⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
