import Hkdf.Proofs.Common.Machine.Boundary
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.ExtractCaller.State
import Hkdf.Proofs.Standard.Initialization.Inner
import Hkdf.Proofs.Common.Pad.Loop
import Hkdf.Proofs.Common.Pad.Model
import Hkdf.Proofs.Common.CallFrame.Stack

set_option autoImplicit false

namespace Hkdf.Proofs.Simple.Extract.Prefix

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.Machine

end Hkdf.Proofs.Simple.Extract.Prefix
