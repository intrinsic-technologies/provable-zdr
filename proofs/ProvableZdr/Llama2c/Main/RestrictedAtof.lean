import ProvableZdr.Llama2c.Main.Restricted
import ProvableZdr.Llama2c.Musl.Fmt.CutFree
import ProvableZdr.Llama2c.Registry.Replay

namespace ProvableZdr.Llama2c.Main
open X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev parserFns : List Sym := "main"::"strlen"::"atoi"::Musl.Fmt.Cuts.chain
noncomputable abbrev parserImage : Image KernelData := Restricted.image parserFns

/- Recheck the zero-temperature conversion using only the parser's symbols. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
run_cmd do
  let imageMap := ({} : Lean.NameMap Lean.Name).insert ``Img.image ``parserImage
  let framed := `ProvableZdr.Llama2c.Main.atofFrameOnParserImage
  Registry.Replay.substitute ``Musl.Fmt.Strtod.atof_withinFrame framed `ProvableZdr.Llama2c.Musl.Fmt imageMap
  Registry.Replay.substitute ``Musl.Fmt.Strtod.atof_within `ProvableZdr.Llama2c.Main.atofOnParserImage
    `ProvableZdr.Llama2c.Musl.Fmt (imageMap.insert ``Musl.Fmt.Strtod.atof_withinFrame framed)

end ProvableZdr.Llama2c.Main
