import ProvableZdr.Llama2c.BuildTokenizer.EncodeKeySites

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-- Saved words in bsearch and its comparator return guard, relative to
    encode's stack before the search call. -/
def bsearchWrites (sp : BitVec 64) : List Range :=
  let p := sp-8
  [(p-8,8),(p-16,8),(p-24,8),(p-32,8),(p-40,8),(p-48,8),(p-64,8),(p-72-8,8)]

def SearchSite.stackWrites (a : SearchSite) (sp : BitVec 64) : List Range :=
  let local_ := match a with
    | .dummy => [(sp+24,8),(sp+16,8)]
    | _ => [(sp+16,8),(sp+24,8)]
  (local_++[(sp-8,8)])++bsearchWrites sp

theorem SearchArgs.saved {v w m} (a : SearchArgs v w m) : CalleeSavedKept v w := by
  refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
  all_goals first | exact congrArg (Value.get 64) (a.kept.get _ (by decide) (by decide))
                  | exact congrArg (fun x : Value => mxcsrControlBits (x.get 32)) (a.kept.get 39 (by decide) (by decide))

theorem SearchArgs.footprint {a : SearchSite} {v w m key src} (args : SearchArgs v w m) :
    a.writes v++(a.activation v w m key src).footprint=a.stackWrites (word v 4) := by
  have core : (a.activation v w m key src).footprint=bsearchWrites (word v 4) := by
    change [(word w 4-8,8),(word w 4-16,8),(word w 4-24,8),(word w 4-32,8),(word w 4-40,8),
      (word w 4-48,8),(word w 4-64,8),(word w 4-72-8,8)]=_
    rw [args.sp]; rfl
  rw [core]; cases a <;> rfl

/-- The caller-visible search result uses only encode's pre-call stack
    address to identify the footprint. All six callee-saved words survive. -/
theorem lookupAt (a : SearchSite) (s : Frames) {v m key src} (r : SearchMemory a v m key src) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      StepsLe Img.image (10+(25+15*(7*key.length+36)+1)) (block a.label a.body v m s)
        (block (a.label+1) a.after o.values o.store s) ∧ Lookup o.store (word o.values 0) key ∧
      CalleeSavedKept v o.values ∧ word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      KeptBytes m o.store (a.stackWrites (word v 4)) := by
  obtain ⟨w,o,path,args,abi,df,kept,found⟩ := searchSite a v m s r
  have sp := abi.2.1.trans (congrArg (·+8) (show (a.activation v w m key src).rsp=word v 4-8 from args.sp))
  exact ⟨o,path,found,args.saved.trans abi.2.2,sp.trans (BitVec.sub_add_cancel ..),df,args.footprint ▸ kept⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
