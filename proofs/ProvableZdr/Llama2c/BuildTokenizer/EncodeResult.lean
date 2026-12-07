import ProvableZdr.Llama2c.BuildTokenizer.EncodeEmit
import ProvableZdr.Llama2c.BuildTokenizer.EncodeGather
import ProvableZdr.Llama2c.BuildTokenizer.EncodeKeySites

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Img.Fn.encode

def emitWrites (base num : BitVec 64) : List Range := [(num,4),(base,4608)]

private def Held (v w : Regs) := RegistersKeptBut [0,1,2,19] v w

private theorem heldWord {v w} (h : Held v w) (i : Nat) (hi : i<Reg.count) (live : i∉([0,1,2,19] : List Nat)) :
    word w i hi=word v i hi := congrArg (Value.get 64) (h.get i hi live)

private theorem compose {v x w} (first : Held v x) (last : RegistersKeptBut [0] x w) : Held v w :=
  fun i hi => (last i (by intro e; apply hi; simp_all)).trans (first i hi)

/-- Both results of a completed search reach the same input-cursor block.
    The footprint retains the NUL-terminated tail and the entire token prefix. -/
theorem emitResult {m v base num buf key ids tail} (s : Frames) (area : EmitArea m base num buf key)
    (reg : EmitAt v base num buf key) (st : Stored m base num ids) (found : Lookup m (word v 0) key)
    (positive : 0<key.length) (cap : key.length≤4) (fits : ids.length+key.length≤1152)
    (text : CString m (word v 3+1) tail) (apart : ∀ r∈emitWrites base num, Apart m (word v 3+1) (tail.length+1) r.1 r.2) :
    ∃ w k extra, StepsLe Img.image 42 (block 29 b29 v m s)
        (if tail=[] then block 5 b5 w k s else block 33 b33 w k s) ∧
      Emission key extra ∧ Stored k base num (ids++extra) ∧ CString k (word w 3) tail ∧
      word w 0=(tail.headD 0).toBitVec.setWidth 64 ∧ word w 3=word v 3+1 ∧
      RegistersKeptBut [0,1,2,3,19] v w ∧ KeptBytes m k (emitWrites base num) := by
  have reach : ∃ w k extra, StepsLe Img.image 39 (block 29 b29 v m s) (block 32 b32 w k s) ∧
      Emission key extra ∧ Stored k base num (ids++extra) ∧ Held v w ∧
      word w 0=(memLoad k (word w 3+1) 8).setWidth 64 ∧ KeptBytes m k (emitWrites base num) := by
    have rd : Readable m (word v 14) 4 := reg.count ▸ area.countRead
    rcases codepointResult s rd found with ⟨x,path,args,absent⟩|⟨x,i,path,args,ax,hi,eq⟩
    · have rx := reg.kept args.held
      obtain ⟨n,ptr⟩ := args.slot st reg.array reg.count (by omega)
      obtain ⟨y,k,emit,held,_,out,fr⟩ := fallbackRun s area rx st positive cap fits n ptr
      have keep : Held v y := fun j hj => (held j hj).trans (args.held j hj)
      have after : CString k (word y 3+1) tail := by
        rw [heldWord keep 3 (by decide) (by decide)]
        exact Trinkle.unchangedString text fr apart
      obtain ⟨w,step,peek,last⟩ := fallbackPeek y k s after.head.1
      have done_ := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 43).length≤2)
      have cur : word w 3=word y 3 := congrArg (Value.get 64) (last.get 3 (by decide) (by decide))
      exact ⟨w,k,_,((path.trans emit).trans done_).mono (by omega),.fallback absent,out,compose keep last,cur ▸ peek,fr⟩
    · obtain ⟨n,ptr⟩ := args.slot st reg.array reg.count (by omega)
      have rx := reg.kept args.held
      have xpos := heldWord args.held 3 (by decide) (by decide)
      have rd : Readable m (word x 3+1) 1 := xpos ▸ text.head.1
      obtain ⟨w,step,peek,last,out,fr⟩ := hitAppend s area st rx.count i (by omega) ax n ptr rd
      have done_ := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 31).length≤3)
      have cur : word w 3=word x 3 := congrArg (Value.get 64) (last.get 3 (by decide) (by decide))
      exact ⟨w,_,[i],(path.trans done_).mono (by decide),.hit i hi eq,out,compose args.held last,cur ▸ peek,fr⟩
  obtain ⟨x,k,extra,body,emitted,out,held,ax,fr⟩ := reach
  have cx := heldWord held 3 (by decide) (by decide)
  have str : CString k (word x 3+1) tail := cx ▸ Trinkle.unchangedString text fr apart
  obtain ⟨w,step,cur,al,last⟩ := advanceInput s str ax
  have done_ := StepsLe.blockAt (F:=ir Img.place_encode) encodeFn step (by decide : max 1 (counts 32).length≤3)
  exact ⟨w,k,extra,body.trans done_,emitted,out,cur ▸ str,al,cx ▸ cur,
    fun i hi => (last i (by intro e; apply hi; simp_all)).trans (held i (by intro e; apply hi; simp_all)),fr⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
