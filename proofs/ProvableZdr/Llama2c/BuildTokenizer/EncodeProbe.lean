import ProvableZdr.Llama2c.BuildTokenizer.EncodeSearchFrame
import ProvableZdr.Llama2c.BuildTokenizer.EncodePair

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Prelude.Execution.CallingConvention (mxcsrControlBits)
open Calls.Tokenizer Musl.Stdio.Formats Musl.Fmt Img.Fn.encode

theorem pairPrintCost (v w : Regs) (m : KernelData) {a b} (ha : a<32000) (hb : b<32000) :
    Print.sprintfBound (pairCall v w m a b)≤32334 := by
  have left : (piece a).length≤27 := (pieceSize a ha).2.1
  have right : (piece b).length≤27 := (pieceSize b hb).2.1
  change Print.replayCost (24+(1400+9*(piece a).length+(1400+9*(piece b).length+108)))
    (57+(10*(piece a++piece b).length+470)) 6+2000≤32334
  simp only [Print.replayCost,List.length_append]; omega

/-- The scan saves the selected pair across both libc calls. The lookup
    geometry is required at the formatter's actual return store. -/
structure ProbeRoom (v : Regs) (m : KernelData) (a b : Nat) (src : Nat → Nat) : Prop where
  slots : PairRoom v m
  format : ∀ w, PairArgs v w m → Print.SprintfEntry (pairCall v w m a b)
  search : ∀ w o, PairArgs v w m → let c := pairCall v w m a b
    c.Returns o → CString o.store (word o.values 12) (piece a++piece b) →
    KeptBytes m o.store ([(word v 4-8,8)]++[Print.output c,Print.scratch c]) →
    SearchMemory .merge o.values o.store (piece a++piece b) src

def pairWrites (sp buf : BitVec 64) (key : List UInt8) : List Range :=
  [(sp-8,8),(buf,key.length+1),(sp-8-BitVec.ofNat 64 sprintfFrame,sprintfFrame)]++SearchSite.merge.stackWrites sp

set_option maxRecDepth 12000 in
/-- One pair probe formats the current pieces, then calls bsearch on that
    same output buffer. A miss excludes every frozen ID, and a hit carries
    its loaded ID and the equality with the concatenation. -/
theorem probeFramed (v : Regs) (m : KernelData) (s : Frames) {a b src} (ha : a<32000) (hb : b<32000)
    (r : ProbeRoom v m a b src) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      StepsLe Img.image 38590 (block 8 b8 v m s) (block 10 b10 o.values o.store s) ∧
      Lookup o.store (word o.values 0) (piece a++piece b) ∧ CalleeSavedKept v o.values ∧
      word o.values 4=word v 4 ∧ o.values[22]=v[22] ∧
      KeptBytes m o.store (pairWrites (word v 4) (word v 12) (piece a++piece b)) := by
  obtain ⟨w,p,fmt,args,abi,df,bytes,_,kept⟩ := pairFormat v m s a b r.slots r.format
  have printSaved : CalleeSavedKept v w := by
    refine ⟨?_,?_,?_,?_,?_,?_,savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (args.kept.get _ (by decide) (by decide))
                    | exact congrArg (fun x : Value => mxcsrControlBits (x.get 32)) (args.kept.get 39 (by decide) (by decide))
  have printed := printSaved.trans abi.2.2
  have ptr : word p.values 12=word v 12 := printed.2.2.1
  have sp : word p.values 4=word v 4 := by
    rw [abi.2.1,show (pairCall v w m a b).rsp=word v 4-8 from args.stack]; exact BitVec.sub_add_cancel ..
  obtain ⟨o,find,hit,searchSaved,restored,sdf,searchFrame⟩ :=
    lookupAt .merge s (r.search w p args abi (ptr ▸ bytes) kept)
  have formatWrites : [(word v 4-8,8)]++[Print.output (pairCall v w m a b),Print.scratch (pairCall v w m a b)]=
      [(word v 4-8,8),(word v 12,(piece a++piece b).length+1),
        (word v 4-8-BitVec.ofNat 64 sprintfFrame,sprintfFrame)] := by
    change [(word v 4-8,8),(word w 7,(piece a++piece b).length+1),(word w 4-BitVec.ofNat 64 sprintfFrame,sprintfFrame)]=_
    rw [args.dst,args.stack]
  rw [formatWrites] at kept
  rw [sp] at searchFrame
  have len := pairFits ha hb
  have cost := pairPrintCost v w m ha hb
  have bound (n k : Nat) (hn : n≤32334) (hk : k+1≤55) :
      9+(n+1)+(10+(25+15*(7*k+36)+1))≤38590 := by omega
  exact ⟨o,(fmt.trans find).mono (bound _ _ cost len),hit,printed.trans searchSaved,restored.trans sp,sdf.trans df,kept.trans searchFrame⟩

theorem probe (v : Regs) (m : KernelData) (s : Frames) {a b src} (ha : a<32000) (hb : b<32000)
    (r : ProbeRoom v m a b src) :
    ∃ o : CFG.Output Value KernelData Reg.count,
      StepsLe Img.image 38590 (block 8 b8 v m s) (block 10 b10 o.values o.store s) ∧
      Lookup o.store (word o.values 0) (piece a++piece b) ∧ CalleeSavedKept v o.values ∧
      word o.values 4=word v 4 ∧ o.values[22]=v[22] := by
  obtain ⟨o,path,found,saved,stack,df,_⟩ := probeFramed v m s ha hb r
  exact ⟨o,path,found,saved,stack,df⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
