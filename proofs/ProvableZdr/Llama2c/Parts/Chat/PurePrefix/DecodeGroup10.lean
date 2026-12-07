import ProvableZdr.Llama2c.Parts.Chat.PurePrefix.DecodeBase
import ProvableZdr.Llama2c.Main.Startup.InstructionTail

namespace ProvableZdr.Llama2c.Parts.Chat.PurePrefix
open ProvableZdr.Llama2c.Img

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem ct_roundf : chatTable ⟨Fn.roundf.fn, place_roundf⟩ = true := by check_chat_decodes
theorem ct___stpcpy : chatTable ⟨Fn.__stpcpy.fn, place___stpcpy⟩ = true := by check_chat_decodes
theorem ct___overflow : chatTable ⟨Fn.__overflow.fn, place___overflow⟩ = true := by check_chat_decodes
theorem ct_close_file : chatTable ⟨Fn.close_file.fn, place_close_file⟩ = true := by check_chat_decodes
theorem ct_vsnprintf : chatTable ⟨Fn.vsnprintf.fn, place_vsnprintf⟩ = true := by check_chat_decodes
theorem ct_printf : chatTable ⟨Fn.printf.fn, place_printf⟩ = true := by check_chat_decodes
theorem ct_sscanf : chatTable ⟨Fn.sscanf.fn, place_sscanf⟩ = true := by check_chat_decodes
theorem ct_sprintf : chatTable ⟨Fn.sprintf.fn, place_sprintf⟩ = true := by check_chat_decodes
theorem ct_strlen : chatTable ⟨Fn.strlen.fn, place_strlen⟩ = true := by check_chat_decodes
theorem ct_putchar : chatTable ⟨Fn.putchar.fn, place_putchar⟩ = true := by check_chat_decodes
theorem ct_exit : chatTable ⟨Fn.exit.fn, place_exit⟩ = true := by check_chat_decodes
theorem ct___sindf : chatTable ⟨Fn.__sindf.fn, place___sindf⟩ = true := by check_chat_decodes
theorem ct___uflow : chatTable ⟨Fn.__uflow.fn, place___uflow⟩ = true := by check_chat_decodes
theorem ct___cosdf : chatTable ⟨Fn.__cosdf.fn, place___cosdf⟩ = true := by check_chat_decodes
theorem ct___stdio_exit : chatTable ⟨Fn.__stdio_exit.fn, place___stdio_exit⟩ = true := by check_chat_decodes
theorem ct___libc_exit_fini : chatTable ⟨Fn.__libc_exit_fini.fn, place___libc_exit_fini⟩ = true := by check_chat_decodes
theorem ct_vsscanf : chatTable ⟨Fn.vsscanf.fn, place_vsscanf⟩ = true := by check_chat_decodes
theorem ct___shlim : chatTable ⟨Fn.__shlim.fn, place___shlim⟩ = true := by check_chat_decodes
theorem ct___do_global_dtors_aux : chatTable ⟨Fn.__do_global_dtors_aux.fn, place___do_global_dtors_aux⟩ = true := by check_chat_decodes
theorem ct___strerror_l : chatTable ⟨Fn.__strerror_l.fn, place___strerror_l⟩ = true := by check_chat_decodes
theorem ct_deregister_tm_clones : chatTable ⟨Fn.deregister_tm_clones.fn, place_deregister_tm_clones⟩ = true := by check_chat_decodes
theorem ct_compare : chatTable ⟨Fn.compare.fn, place_compare⟩ = true := by check_chat_decodes
theorem ct_mbsinit : chatTable ⟨Fn.mbsinit.fn, place_mbsinit⟩ = true := by check_chat_decodes
theorem ct___math_xflowf : chatTable ⟨Fn.__math_xflowf.fn, place___math_xflowf⟩ = true := by check_chat_decodes

open X86 X86Proofs.VM LinuxUser LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open ProvableZdr.Llama2c.Main.Startup.Instruction

/-- The final two instructions in __mremap have a short linked fetch.
    Static selection on the available executable bytes also selects the physical form. -/
theorem mremapObserved {l : Launch} {x : State image} {u}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (fn : u.fn = "__mremap")
    (inputs : StepInputs) : Observed l x.machine (.run inputs) := by
  let e : Entry KernelData := ⟨Fn.__mremap.fn, place___mremap⟩
  have lookup : image.entry u.fn = some e := by rw [fn]; rfl
  let j := e.fn.code.firsts.get u.label + u.index
  have pc : Thread.pc image u = some (e.place.pc e.fn.code j) := by
    simp only [Thread.pc, Thread.nextAddr, lookup, Option.map_some]; rfl
  have off : e.fn.code.offsets.get j ∈ 0 :: Linux.Decode.tableVals e.fn.code.offsets :=
    List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _)
  have sites : (0 :: Linux.Decode.tableVals Fn.__mremap.code.offsets).all (fun i =>
      let a := place___mremap.base + BitVec.ofNat 64 i
      decide (0x401000 ≤ a.toNat ∧ a.toNat ≤ 0x412056) &&
        cleanForm (Decode.selectForm features64 ⟨(textPrefix a).toArray⟩)) = true := by
    delta Decode.selectForm X86.Syntax.Form.ofNames
    simp only [← Array.findSome?_toList]
    decide +kernel
  obtain ⟨size, cert⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sites _ off)
  obtain ⟨lo, hi⟩ := of_decide_eq_true size
  have ext := fetchExtends ag run pc lo hi
  refine ⟨by simp [Composition.callAt], ?_⟩
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  cases dec : Decode.selectForm features64 ⟨(textPrefix (e.place.pc e.fn.code j)).toArray⟩ with
  | error err => change cleanForm (Decode.selectForm features64 ⟨(textPrefix (e.place.pc e.fn.code j)).toArray⟩) = true at cert; rw [dec] at cert; contradiction
  | ok f =>
    change cleanForm (Decode.selectForm features64 ⟨(textPrefix (e.place.pc e.fn.code j)).toArray⟩) = true at cert
    rw [dec] at cert
    have clean : (!Forbidden f) = true := cert
    exact ⟨f, Linux.Decode.selectForm_ext ext dec, by simp only [AllowedIn, allowedAt, clean, Bool.true_or]⟩

end ProvableZdr.Llama2c.Parts.Chat.PurePrefix
