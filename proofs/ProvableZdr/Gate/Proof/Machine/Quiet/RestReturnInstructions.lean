import ProvableZdr.Gate.Proof.Sub.EmitCuts.BootReturn

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup Sub.EmitCuts
open BootReturn (writes_not_mem)

abbrev extraRets : List Nat := [0x4000f8,0x400157,0x400308,0x40032a]
set_option hygiene false in
/-- Check a measured RET against its placed instruction and stack guard. -/
local macro "ret_instr " fn:ident "," place:ident "," idx:num "," body:ident "," code:ident "," pc:num : tactic =>
  `(tactic|
    (refine ⟨⟨⟨⟨$fn, $place⟩, 2, $idx, $body $place⟩, by rw [atPC]; kernel_rfl, ?_⟩,
        fun _ => mid.of_inputs, ?_⟩
     · intro t view j
       obtain ⟨rip, pre⟩ := mkPre t view j
       rw [rip]
       simp [$body:ident, Control.guards, show ($place).pc $code $idx = ($pc : BitVec 64) from rfl]
       exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
     · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction))

/-- `Control.GateInstruction` at the NSM, random, mmap, and clock returns (`RetGuard` rows). -/
theorem extra_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP.toNat ∈ extraRets)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ (t : KernelState)
      (same : Control.GuardFrame t s)
      (j : StepInputs), t.RIP = s.RIP ∧ ForAllInputs (DataRetPre s.RIP) (attemptState t j.bits) := by
    intro t same j
    have rip : t.RIP = s.RIP := same.rip
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  have toBv (n : Nat) (hn : s.RIP.toNat = n) : s.RIP = BitVec.ofNat 64 n :=
    BitVec.eq_of_toNat_eq (by
      have hlt : n < 2^64 := hn ▸ s.RIP.isLt
      rw [hn]; exact (Nat.mod_eq_of_lt hlt).symm)
  simp only [extraRets,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with h | h | h | h
  · have atPC : s.RIP = 0x4000f8 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4000e0.fn, Img.place_f_4000e0, 7, Img.Fn.f_4000e0.b2, Img.Fn.f_4000e0.code, 0x4000f8
  · have atPC : s.RIP = 0x400157 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400140.fn, Img.place_f_400140, 7, Img.Fn.f_400140.b2, Img.Fn.f_400140.code, 0x400157
  · have atPC : s.RIP = 0x400308 := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_4002e0.fn, Img.place_f_4002e0, 8, Img.Fn.f_4002e0.b2, Img.Fn.f_4002e0.code, 0x400308
  · have atPC : s.RIP = 0x40032a := toBv _ h
    rw [atPC] at mkPre
    ret_instr Img.Fn.f_400310.fn, Img.place_f_400310, 8, Img.Fn.f_400310.b2, Img.Fn.f_400310.code, 0x40032a

end ProvableZdr.Gate.Proof.QuietRest
