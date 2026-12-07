import ProvableZdr.Llama2c.Musl.Fn.Strlen
import ProvableZdr.Llama2c.Musl.Fn.Atoi
import ProvableZdr.Llama2c.Musl.Fmt.Scan.Keep

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
set_option maxRecDepth 16000

/-- All the raw fields used by atof's MXCSR and x87 preconditions. -/
structure FPKept (v w : Regs) : Prop where
  mx : w[39]=v[39]
  sw : w[48]=v[48]
  tw : w[50]=v[50]
  cw : w[51]=v[51]

theorem FPKept.trans {v w z} (a : FPKept v w) (b : FPKept w z) : FPKept v z :=
  ⟨b.mx.trans a.mx,b.sw.trans a.sw,b.tw.trans a.tw,b.cw.trans a.cw⟩

private theorem strlenLookup : Img.image.func "strlen"=some (Img.Fn.strlen.ir Img.place_strlen) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.strlen.fn,Img.place_strlen⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="strlen")) rfl

private def fpRegs : List (Fin Reg.count) := [39,48,50,51]

private theorem strlenPass : fpRegs.all (fun r => Table.all (fun b =>
    Body.passes (2^r.val) b && Musl.Fmt.Scan.Body.localOnly b) (Img.Fn.strlen.blockTable Img.place_strlen))=true := by
  decide +kernel

private theorem leafKeeps {f : Sym} {F : Func KernelData} {tbl : Table (Body KernelData)}
    (lookup : Img.image.func f=some F) (blocks : ∀ b, F.blocks b=tbl.get? b)
    (passes : fpRegs.all (fun r => Table.all (fun b => Body.passes (2^r.val) b && Musl.Fmt.Scan.Body.localOnly b) tbl)=true)
    {v m t B o} (entry : Thread.enterFn Img.image f v m []=some t) (run : ExecWithin Img.image B t o) : FPKept v o.values := by
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup] at entry
  cases hb : F.blocks F.entry with
  | none => rw [hb] at entry; cases entry
  | some body =>
    rw [hb] at entry
    cases entry
    obtain ⟨k,w,_,steps,done_⟩ := run
    have reg (r : Fin Reg.count) (hr : r∈fpRegs) : o.values[r.val]=v[r.val] :=
      Musl.Fmt.Scan.leaf_keeps lookup r.isLt (Musl.Fmt.Scan.table_blocks blocks (List.all_eq_true.mp passes r hr))
        k _ body v m w o hb steps done_
    exact ⟨reg 39 (by decide),reg 48 (by decide),reg 50 (by decide),reg 51 (by decide)⟩

def strlenFP : FnSpec KernelData := {Strlen.spec with post := fun c o => Strlen.spec.post c o ∧ FPKept c.args o.values}

theorem strlenFPWithin : SatisfiesWithin Img.image "strlen" strlenFP (fun c => 5*c.length+18) := by
  rintro c v m pre
  obtain ⟨entry,o,start,run,post⟩ := Strlen.within c v m pre
  refine ⟨entry,o,start,run,post,?_⟩
  have args : v=c.args := pre.1.1
  exact args ▸ leafKeeps strlenLookup (fun _ => rfl) strlenPass start run

private theorem atoiLookup : Img.image.func "atoi"=some (Img.Fn.atoi.ir Img.place_atoi) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.atoi.fn,Img.place_atoi⟩)
    (i:=Img.entries.findIdx (fun e => e.fn.name=="atoi")) rfl

private theorem atoiPass : fpRegs.all (fun r => Table.all (fun b =>
    Body.passes (2^r.val) b && Musl.Fmt.Scan.Body.localOnly b) (Img.Fn.atoi.blockTable Img.place_atoi))=true := by
  decide +kernel

def atoiFP : FnSpec KernelData := {Atoi.spec with post := fun c o => Atoi.spec.post c o ∧ FPKept c.args o.values}

theorem atoiFPWithin : SatisfiesWithin Img.image "atoi" atoiFP (fun c => 8*(c.firstDigit::c.rest).length+24) := by
  rintro c v m pre
  obtain ⟨entry,o,start,run,post⟩ := Atoi.within c v m pre
  refine ⟨entry,o,start,run,post,?_⟩
  have args : v=c.args := pre.1.1
  exact args ▸ leafKeeps atoiLookup (fun _ => rfl) atoiPass start run

end ProvableZdr.Llama2c.Main
