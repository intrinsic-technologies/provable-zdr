import ProvableZdr.Llama2c.Main.TemperatureStore
import ProvableZdr.Llama2c.Musl.Fn.Strlen
import ProvableZdr.Llama2c.Musl.Fn.Atoi
import ProvableZdr.Llama2c.Img.Evals1
import ProvableZdr.Llama2c.Img.Evals6

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

/-- The two argv bounds both equal argv+80 for argc=12. R15 points sixteen
    bytes before the current flag and increases by sixteen after its handler. -/
structure Cursor (base sp : BitVec 64) (i : Nat) (v : Regs) : Prop where
  stack : word v 4=sp
  bx : word v 3=base+80
  bp : word v 5=base+80
  cursor : word v 15=base+BitVec.ofNat 64 (16*i)
  seed : word v 13=(if i≤3 then 0 else 1)
  steps : word v 12=(if i≤4 then 256 else 512)

structure Saved (v w : Regs) : Prop where
  bx : word w 3=word v 3
  sp : word w 4=word v 4
  bp : word w 5=word v 5
  steps : word w 12=word v 12
  seed : word w 13=word v 13
  ptr : word w 15=word v 15
  controls : savedControls w=savedControls v

theorem Saved.ofKeep {v w : Regs} (h : Keep v w) : Saved v w :=
  ⟨congrArg (Value.get 64) h.1,congrArg (Value.get 64) h.2.1,congrArg (Value.get 64) h.2.2.1,
   congrArg (Value.get 64) h.2.2.2.1,congrArg (Value.get 64) h.2.2.2.2.1,
   congrArg (Value.get 64) h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

theorem Saved.ofABI {v w : Regs} (h : CalleeSavedKept v w) (sp : word w 4=word v 4) : Saved v w :=
  ⟨h.1,sp,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

theorem Saved.trans {v w z : Regs} (a : Saved v w) (b : Saved w z) : Saved v z :=
  ⟨b.bx.trans a.bx,b.sp.trans a.sp,b.bp.trans a.bp,b.steps.trans a.steps,b.seed.trans a.seed,
    b.ptr.trans a.ptr,b.controls.trans a.controls⟩

theorem Cursor.kept {base sp i v w} (a : Cursor base sp i v) (h : Saved v w) : Cursor base sp i w :=
  ⟨h.sp.trans a.stack,h.bx.trans a.bx,h.bp.trans a.bp,h.ptr.trans a.cursor,h.seed.trans a.seed,h.steps.trans a.steps⟩

def flag (i : Fin 5) : Flag := #[Flag.tokenizer,.mode,.temperature,.seed,.steps][i.val]

def effects (f : Flag) (sp : BitVec 64) : List Range :=
  match f with
  | .tokenizer => [(sp+16,8)]
  | .mode => [(sp+8,8)]
  | .temperature => [(sp-8,8),(sp-8672,8664),(sp+4,4)]
  | .seed | .steps => [(sp-8,8)]

end ProvableZdr.Llama2c.Main.Argv
