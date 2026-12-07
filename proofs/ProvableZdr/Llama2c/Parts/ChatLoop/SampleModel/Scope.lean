import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel.Files

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior Img
open Parts.Chat Parts.Chat.NativePrompt

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- Static direct callees of forward, including the argument-reduction path of sincosf. -/
def functions : List Sym := [
  "__cosdf", "__math_invalidf", "__math_oflowf", "__math_uflowf",
  "__math_xflowf", "__rem_pio2_large", "__rem_pio2f", "__sindf",
  "expf", "floor", "forward", "matmul",
  "memcpy", "memset", "powf", "quantize",
  "roundf", "scalbn", "sincosf", "sqrtf"]

def count (f : Sym) := if f ∈ functions then Certificates.ChatCode.Closure.chatCount f else 0

private theorem member {f} (h : 0 < count f) : f ∈ functions := by
  by_cases ok : f ∈ functions
  · exact ok
  · simp [count,ok] at h

theorem scopeLabels {f} (h : 0 < count f) (b : Nat) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ Certificates.ChatCode.ReachExt.chatReach f b ∧ f ≠ "main" := by
  have table : functions.all (fun g => decide (g ∈ Certificates.ChatCode.Closure.chatNames ∧ g ≠ "printf_core" ∧ g ≠ "main")) = true := by decide +kernel
  obtain ⟨chat,away,inner⟩ := of_decide_eq_true (List.all_eq_true.mp table f (member h))
  refine ⟨.inl chat,?_,inner⟩
  unfold Certificates.ChatCode.ReachExt.chatReach
  split <;> simp_all

private def Addresses (e : Entry KernelData) : Prop :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all
    (fun k => MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 k)) = true

private structure Checked (f : Sym) (e : Entry KernelData) : Prop where
  edges : ∀ b body, e.func.blocks b = some body → ClosureCertificate.targets count f body = true
  pc : Addresses e
  files : ∀ b body, e.func.blocks b = some body → BodyKeeps body

private theorem checked___cosdf : Checked "__cosdf" ⟨Fn.__cosdf.fn,place___cosdf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__cosdf.blockTable place___cosdf) (p := ClosureCertificate.targets count "__cosdf") rfl hit, by unfold Addresses; decide +kernel, files___cosdf⟩

private theorem checked___math_invalidf : Checked "__math_invalidf" ⟨Fn.__math_invalidf.fn,place___math_invalidf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__math_invalidf.blockTable place___math_invalidf) (p := ClosureCertificate.targets count "__math_invalidf") rfl hit, by unfold Addresses; decide +kernel, files___math_invalidf⟩

private theorem checked___math_oflowf : Checked "__math_oflowf" ⟨Fn.__math_oflowf.fn,place___math_oflowf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__math_oflowf.blockTable place___math_oflowf) (p := ClosureCertificate.targets count "__math_oflowf") rfl hit, by unfold Addresses; decide +kernel, files___math_oflowf⟩

private theorem checked___math_uflowf : Checked "__math_uflowf" ⟨Fn.__math_uflowf.fn,place___math_uflowf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__math_uflowf.blockTable place___math_uflowf) (p := ClosureCertificate.targets count "__math_uflowf") rfl hit, by unfold Addresses; decide +kernel, files___math_uflowf⟩

private theorem checked___math_xflowf : Checked "__math_xflowf" ⟨Fn.__math_xflowf.fn,place___math_xflowf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__math_xflowf.blockTable place___math_xflowf) (p := ClosureCertificate.targets count "__math_xflowf") rfl hit, by unfold Addresses; decide +kernel, files___math_xflowf⟩

private theorem checked___rem_pio2_large : Checked "__rem_pio2_large" ⟨Fn.__rem_pio2_large.fn,place___rem_pio2_large⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__rem_pio2_large.blockTable place___rem_pio2_large) (p := ClosureCertificate.targets count "__rem_pio2_large") rfl hit, by unfold Addresses; decide +kernel, files___rem_pio2_large⟩

private theorem checked___rem_pio2f : Checked "__rem_pio2f" ⟨Fn.__rem_pio2f.fn,place___rem_pio2f⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__rem_pio2f.blockTable place___rem_pio2f) (p := ClosureCertificate.targets count "__rem_pio2f") rfl hit, by unfold Addresses; decide +kernel, files___rem_pio2f⟩

private theorem checked___sindf : Checked "__sindf" ⟨Fn.__sindf.fn,place___sindf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.__sindf.blockTable place___sindf) (p := ClosureCertificate.targets count "__sindf") rfl hit, by unfold Addresses; decide +kernel, files___sindf⟩

private theorem checked_expf : Checked "expf" ⟨Fn.expf.fn,place_expf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.expf.blockTable place_expf) (p := ClosureCertificate.targets count "expf") rfl hit, by unfold Addresses; decide +kernel, files_expf⟩

private theorem checked_floor : Checked "floor" ⟨Fn.floor.fn,place_floor⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.floor.blockTable place_floor) (p := ClosureCertificate.targets count "floor") rfl hit, by unfold Addresses; decide +kernel, files_floor⟩

private theorem checked_forward : Checked "forward" ⟨Fn.forward.fn,place_forward⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.forward.blockTable place_forward) (p := ClosureCertificate.targets count "forward") rfl hit, by unfold Addresses; decide +kernel, files_forward⟩

private theorem checked_matmul : Checked "matmul" ⟨Fn.matmul.fn,place_matmul⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.matmul.blockTable place_matmul) (p := ClosureCertificate.targets count "matmul") rfl hit, by unfold Addresses; decide +kernel, files_matmul⟩

private theorem checked_memcpy : Checked "memcpy" ⟨Fn.memcpy.fn,place_memcpy⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.memcpy.blockTable place_memcpy) (p := ClosureCertificate.targets count "memcpy") rfl hit, by unfold Addresses; decide +kernel, files_memcpy⟩

private theorem checked_memset : Checked "memset" ⟨Fn.memset.fn,place_memset⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.memset.blockTable place_memset) (p := ClosureCertificate.targets count "memset") rfl hit, by unfold Addresses; decide +kernel, files_memset⟩

private theorem checked_powf : Checked "powf" ⟨Fn.powf.fn,place_powf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.powf.blockTable place_powf) (p := ClosureCertificate.targets count "powf") rfl hit, by unfold Addresses; decide +kernel, files_powf⟩

private theorem checked_quantize : Checked "quantize" ⟨Fn.quantize.fn,place_quantize⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.quantize.blockTable place_quantize) (p := ClosureCertificate.targets count "quantize") rfl hit, by unfold Addresses; decide +kernel, files_quantize⟩

private theorem checked_roundf : Checked "roundf" ⟨Fn.roundf.fn,place_roundf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.roundf.blockTable place_roundf) (p := ClosureCertificate.targets count "roundf") rfl hit, by unfold Addresses; decide +kernel, files_roundf⟩

private theorem checked_scalbn : Checked "scalbn" ⟨Fn.scalbn.fn,place_scalbn⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.scalbn.blockTable place_scalbn) (p := ClosureCertificate.targets count "scalbn") rfl hit, by unfold Addresses; decide +kernel, files_scalbn⟩

private theorem checked_sincosf : Checked "sincosf" ⟨Fn.sincosf.fn,place_sincosf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.sincosf.blockTable place_sincosf) (p := ClosureCertificate.targets count "sincosf") rfl hit, by unfold Addresses; decide +kernel, files_sincosf⟩

private theorem checked_sqrtf : Checked "sqrtf" ⟨Fn.sqrtf.fn,place_sqrtf⟩ :=
  ⟨fun _ _ hit => Table.all_get? (t := Fn.sqrtf.blockTable place_sqrtf) (p := ClosureCertificate.targets count "sqrtf") rfl hit, by unfold Addresses; decide +kernel, files_sqrtf⟩

private theorem table {f e} (h : 0 < count f) (hit : image.entry f = some e) : Checked f e := by
  have mem := member h
  simp only [functions,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases Option.some.inj ((show image.entry "__cosdf" = some ⟨Fn.__cosdf.fn,place___cosdf⟩ from rfl).symm.trans hit)
    exact checked___cosdf
  · cases Option.some.inj ((show image.entry "__math_invalidf" = some ⟨Fn.__math_invalidf.fn,place___math_invalidf⟩ from rfl).symm.trans hit)
    exact checked___math_invalidf
  · cases Option.some.inj ((show image.entry "__math_oflowf" = some ⟨Fn.__math_oflowf.fn,place___math_oflowf⟩ from rfl).symm.trans hit)
    exact checked___math_oflowf
  · cases Option.some.inj ((show image.entry "__math_uflowf" = some ⟨Fn.__math_uflowf.fn,place___math_uflowf⟩ from rfl).symm.trans hit)
    exact checked___math_uflowf
  · cases Option.some.inj ((show image.entry "__math_xflowf" = some ⟨Fn.__math_xflowf.fn,place___math_xflowf⟩ from rfl).symm.trans hit)
    exact checked___math_xflowf
  · cases Option.some.inj ((show image.entry "__rem_pio2_large" = some ⟨Fn.__rem_pio2_large.fn,place___rem_pio2_large⟩ from rfl).symm.trans hit)
    exact checked___rem_pio2_large
  · cases Option.some.inj ((show image.entry "__rem_pio2f" = some ⟨Fn.__rem_pio2f.fn,place___rem_pio2f⟩ from rfl).symm.trans hit)
    exact checked___rem_pio2f
  · cases Option.some.inj ((show image.entry "__sindf" = some ⟨Fn.__sindf.fn,place___sindf⟩ from rfl).symm.trans hit)
    exact checked___sindf
  · cases Option.some.inj ((show image.entry "expf" = some ⟨Fn.expf.fn,place_expf⟩ from rfl).symm.trans hit)
    exact checked_expf
  · cases Option.some.inj ((show image.entry "floor" = some ⟨Fn.floor.fn,place_floor⟩ from rfl).symm.trans hit)
    exact checked_floor
  · cases Option.some.inj ((show image.entry "forward" = some ⟨Fn.forward.fn,place_forward⟩ from rfl).symm.trans hit)
    exact checked_forward
  · cases Option.some.inj ((show image.entry "matmul" = some ⟨Fn.matmul.fn,place_matmul⟩ from rfl).symm.trans hit)
    exact checked_matmul
  · cases Option.some.inj ((show image.entry "memcpy" = some ⟨Fn.memcpy.fn,place_memcpy⟩ from rfl).symm.trans hit)
    exact checked_memcpy
  · cases Option.some.inj ((show image.entry "memset" = some ⟨Fn.memset.fn,place_memset⟩ from rfl).symm.trans hit)
    exact checked_memset
  · cases Option.some.inj ((show image.entry "powf" = some ⟨Fn.powf.fn,place_powf⟩ from rfl).symm.trans hit)
    exact checked_powf
  · cases Option.some.inj ((show image.entry "quantize" = some ⟨Fn.quantize.fn,place_quantize⟩ from rfl).symm.trans hit)
    exact checked_quantize
  · cases Option.some.inj ((show image.entry "roundf" = some ⟨Fn.roundf.fn,place_roundf⟩ from rfl).symm.trans hit)
    exact checked_roundf
  · cases Option.some.inj ((show image.entry "scalbn" = some ⟨Fn.scalbn.fn,place_scalbn⟩ from rfl).symm.trans hit)
    exact checked_scalbn
  · cases Option.some.inj ((show image.entry "sincosf" = some ⟨Fn.sincosf.fn,place_sincosf⟩ from rfl).symm.trans hit)
    exact checked_sincosf
  · cases Option.some.inj ((show image.entry "sqrtf" = some ⟨Fn.sqrtf.fn,place_sqrtf⟩ from rfl).symm.trans hit)
    exact checked_sqrtf

def forwardClosure : ClosureCertificate where
  count := count
  userPC := fun _ p => MallocReach.ordinaryPC p = true
  blocks := fun h hit => (table h hit).edges
  addresses := fun h hit i => List.all_eq_true.mp (table h hit).pc _
    (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ i))

theorem forwardWrites : ClosureWrites forwardClosure := fun h hit => (table h hit).files

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleModel
