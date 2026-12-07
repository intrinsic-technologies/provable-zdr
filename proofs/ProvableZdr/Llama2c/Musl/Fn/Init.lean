import ProvableZdr.Llama2c.Img.Evals0
import ProvableZdr.Llama2c.Basic.Common

/-! The release `_init` at 0x401000 pushes RAX, pops RAX and returns. The
scratch write survives below the entry stack pointer. -/
namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem func_init : image.func "_init" = some (Fn._init.ir place__init) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn._init.fn, place__init⟩)
    (i := entries.findIdx (fun e => e.fn.name == "_init")) rfl

def initSpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Writable image.code m (c.rsp - 8) 8 ∧
    Readable m (c.rsp - 8) 8 ∧ Apart m c.rsp 8 (c.rsp - 8) 8
  post c o := c.Returns o ∧ word o.values 0 = word c.args 0 ∧
    o.values[22] = c.args[22] ∧ o.values[51] = c.args[51] ∧
    KeptBytes c.mem o.store [(c.rsp - 8, 8)]

/-- Both ELF stubs have the same three instructions and memory effects. -/
theorem pushPopRet_within {name : Sym} {F : Func KernelData} {body : Body KernelData}
    (found : image.func name=some F) (entryBlock : F.blocks F.entry=some body)
    (instructions : (F.counts F.entry).length≤3)
    (evaluation : ∀ v m, body.eval (dialect image.code) v m =
      (Fn._init.b0 place__init).eval (dialect image.code) v m) :
    SatisfiesWithin image name initSpec (fun _ => 3) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ⟨retRead, retLow⟩, writable, scratchRead, apart⟩
  let v := c.args
  let m := c.mem
  let w := word v 0
  let m' := memStore m (c.rsp - 8) w
  have popped : memLoad m' (c.rsp - 8) 64 = w :=
    memLoad_memStore_kernel image.code m _ (by decide) (by decide) w writable
  have ret : memLoad m' c.rsp 64 = c.ret := memLoad_memStore_apart_kernel m w retRead.1 apart
  have keep := KeptBytes.store m (c.rsp - 8) w
  let t : Thread KernelData := ⟨name, F.entry, 0, ⟨v, body, m⟩, []⟩
  have entry : Thread.enterFn image name v m [] = some t := by
    rw [Thread.enterFn_of_func found,Thread.enter_of_blocks found entryBlock]
  refine ⟨t, ?_, entry, ExecWithin.doneAt found ?step instructions, ?post⟩
  case step =>
    rw [Thread.blockStep_enter found, evaluation, Fn._init.b0_eval]
    simp only [show Value.get 64 v[4] = c.rsp from rfl, show Value.get 64 v[0] = w from rfl,
      show memStore m (c.rsp - 8) w = m' from rfl, show Writable image.code m (c.rsp - 8) 8 from writable,
      show Readable m' (c.rsp - 8) 8 from keep.readable scratchRead,
      show Readable m' c.rsp 8 from keep.readable retRead, ret, retLow,
      and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  case post =>
    exact ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      popped, rfl, rfl, keep⟩

theorem init_within : SatisfiesWithin image "_init" initSpec (fun _ => 3) :=
  pushPopRet_within func_init (body:=Fn._init.b0 place__init) rfl (by decide) (fun _ _ => rfl)

end ProvableZdr.Llama2c
