import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread

abbrev fp (c : Call) := word c.args 1
abbrev dst (c : Call) := word c.args 7
abbrev size (c : Call) := word c.args 6

end ProvableZdr.Llama2c.Musl.Stdio.Fread
