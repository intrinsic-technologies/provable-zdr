import P256.Proofs.Sec1.Wrapper.Call
import ProvableZdr.Gate.CryptoBridge.Walk.P256Initialized
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.Guards

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper
attribute [local instance] bodyBindings

/-- At tick 21 the CALL has pushed the wrapper return address and the
decoder receives the observed slice, its length and its stack destination. -/
theorem sec1_decoder_call_source {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = sec1Op.entry) (machine : MachineReady initial)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 21 initial t ∧
      DecoderEntry initial t input (returnBoundary initial) ∧ Sec1At v 21 0x10e4e0 ∧
      t.regValue .rsi = memLoad initial.external (initial.regValue .rdi) 64 := by
  obtain ⟨start, first, init⟩ := initialize_exact machine.1 machine.2 valid.choose_spec
  have base := sec1InitializedRows v rc ep call entry machine valid obs fp src
  obtain ⟨s, toS, guarded, args⟩ := sec1_guard_prefix v rc ep call machine valid obs fp src first init base
  obtain ⟨t, three, decoded, pointer⟩ := decoder_entry_source machine.1 machine.2 valid.choose_spec guarded
  have key : (operation .sec1).2.image ≠ .aesGcm := by decide
  have dest : Sec1At v 19 0x101834 := args.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  have count : Sec1At v 20 0x101837 := dest.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ hf => hf)
  obtain ⟨a, two, _, pc, _, _, frame⟩ := call_arguments guarded.ready guarded.loaded
    (outer_boundary valid.choose_spec machine.2 machine.1) guarded.rip
  have site : StackPush.Located table (Sec1.inside e) _ _ _ _ _ 20 GuardOp.live 0x101837 232 :=
    ⟨count.paired, fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans (toS.trans two))
      exact ⟨pc, (frame.read (n := 64) (r := 4) (by simp)).trans guarded.rsp⟩⟩
  have pushed := site.push key v rc ep call machine valid fp src (value := .imm 0x10183c) (target := 0x10e4e0)
    (StackPush.register rfl rfl rfl)
    (fun a inStack page => call_stack_avoids valid.choose_spec a inStack (.inr page)) (by decide) (by decide)
  exact ⟨t, toS.trans three, decoded, ⟨pushed.paired, fun here => (pushed.position here).1⟩,pointer⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
