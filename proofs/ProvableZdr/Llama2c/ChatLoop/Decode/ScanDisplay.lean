import ProvableZdr.Llama2c.ChatLoop.Decode.ScanMemory
import ProvableZdr.Llama2c.ChatLoop.Decode.ScanSaved

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs Musl.Stdio.Formats Musl.Fmt
open Compute.Greedy (Site)

def outputBytes (p : ScanPiece) := match p.result.2 with | some x => single x | none => p.bytes
def outputPtr (p : ScanPiece) (tok src : BitVec 64) := match p.result.2 with
  | some x => byteAddress tok x | none => src

def charge (p : ScanPiece) := if Filter.emits (outputBytes p) then (outputBytes p).length else 0

theorem outputLength (p : ScanPiece) : (outputBytes p).length≤p.bytes.length := by
  cases p with
  | encoded hi lo => simp only [outputBytes,ScanPiece.result,ScanPiece.bytes,single]; split <;> simp
  | short | mismatch => exact Nat.le_refl _

/-- Newly produced bytes at the chosen terminal block, for any of the
    32,000 frozen vocabulary entries and either setting of the BOS flag. -/
theorem releaseCharge {p : ScanPiece} {id} (valid : id<32000) (bos : Bool)
    (bytes : p.bytes=(if bos then strip (Calls.Tokenizer.piece id) else Calls.Tokenizer.piece id)) :
    charge p≤Spec.Llama2c.maxPiece ∧ (Filter.emits (outputBytes p)=false → charge p=0) := by
  have trimmed (s : List UInt8) : (strip s).length≤s.length := by
    cases s with
    | nil => decide
    | cons b bs => by_cases space : b=32 <;> simp [strip,space]
  have length := outputLength p
  rw [bytes] at length
  have max := (Calls.Tokenizer.pieceSize id valid).2.1
  have bound : (outputBytes p).length≤Spec.Llama2c.maxPiece := by
    cases bos
    · exact Nat.le_trans length max
    · exact Nat.le_trans length (Nat.le_trans (trimmed _) max)
  unfold charge
  cases Filter.emits (outputBytes p) <;> simp [bound]

private theorem savedABI {v w} (h : Keep v w) : CalleeSavedKept v w := by
  obtain ⟨a,_,b,c,d,e,f,g⟩ := h
  exact ⟨congrArg (Value.get 64) a,congrArg (Value.get 64) b,congrArg (Value.get 64) c,
    congrArg (Value.get 64) d,congrArg (Value.get 64) e,congrArg (Value.get 64) f,g⟩

/-- Run one linked scanner activation, route success, mismatch or EOF, then
    apply safe_printf's byte filter. The selected token survives in ECX on
    the later-turn paths. The terminal string is ready for the FILE calls. -/
theorem display {s v m p tok bound} (bos : Bool) (h : Input s v m p) (positive : 0<(Filter.pointer s v).toNat)
    (earlier : s=.subsequent → bos=true → memLoad m (word v 4+72) 32=(word v 1).setWidth 32)
    (object : memLoad m (word v 4+32) 64=tok)
    (pairs : ∀ x, CString m (byteAddress tok x) (single x) ∧
      Apart m (byteAddress tok x) ((single x).length+1) (bottom v) 1224)
    (callee : Runs (activation s bos v m p) bound) :
    ∃ w n, StepsLe Img.image (bound+33) (scanBlock s bos v m)
        (Filter.block s (if Filter.emits (outputBytes p) then .print else .flush) w n) ∧
      Filter.pointer s w=outputPtr p tok (Filter.pointer s v) ∧ CString n (Filter.pointer s w) (outputBytes p) ∧
      word w 4=word v 4 ∧ CalleeSavedKept v w ∧ w[22]=v[22] ∧
      (s=.subsequent → (word w 1).setWidth 32=(word v 1).setWidth 32) ∧ KeptBytes m n (writes s bos v) := by
  obtain ⟨o,callStep,result,sp,df,f,allWrites⟩ := scan h bos callee
  have retained := recovered h.room sp earlier f
  obtain ⟨u,route,keep,dfU,restored,token⟩ := routed s bos positive retained
  have wasHit : ((word o.values 0).setWidth 32==1)=p.result.2.isSome := by
    rw [result.2.1]; cases p <;> rfl
  rw [wasHit] at route restored
  have finish := callStep.trans route
  have spU : word u 4=word v 4 := (congrArg (Value.get 64) keep.2.1).trans sp
  have calleeABI : CalleeSavedKept v o.values := result.1.2.2
  have saved := calleeABI.trans (savedABI keep)
  have dU := dfU.trans df
  cases value : p.result.2 with
  | none =>
    simp only [value,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at finish restored
    have ptr := restored trivial
    have str := Trinkle.unchangedString h.text allWrites (outside h.room h.textApart s bos)
    obtain ⟨w,test,last⟩ := Filter.safePrint (s:=s) (ptr ▸ str)
    have out : outputBytes p=p.bytes := by simp [outputBytes,value]
    have addr : outputPtr p tok (Filter.pointer s v)=Filter.pointer s v := by simp [outputPtr,value]
    have pw := (last.ptr s).trans ptr
    rw [out,addr]
    exact ⟨w,o.store,(finish.trans test).mono (by omega),pw,pw ▸ str,
      (congrArg (Value.get 64) last.saved.2.1).trans spU,saved.trans (savedABI last.saved),last.df.trans dU,
      fun sub => (congrArg (fun x : Value => (x.get 64).setWidth 32) last.rcx).trans (token sub),allWrites⟩
  | some x =>
    simp only [value,Option.isSome_some,↓reduceIte] at finish
    have val := result.2.2
    rw [value] at val
    have byte := h.room.readAt 1216 1 (by decide) (by decide)
    rw [plus v 96] at byte
    obtain ⟨rd,load⟩ := tokenizerSlot h.room allWrites
    have str := Trinkle.unchangedString (pairs x).1 allWrites (outside h.room (pairs x).2 s bos)
    obtain ⟨w,test,pw,last⟩ := encodedPrint (v:=u) s x (spU ▸ allWrites.readable byte) (spU ▸ val)
      (spU ▸ rd) (spU ▸ load.trans object) str
    have out : outputBytes p=single x := by simp [outputBytes,value]
    have addr : outputPtr p tok (Filter.pointer s v)=byteAddress tok x := by simp [outputPtr,value]
    rw [out,addr]
    exact ⟨w,o.store,(finish.trans test).mono (by omega),pw,pw ▸ str,
      (congrArg (Value.get 64) last.kept.2.1).trans spU,saved.trans (savedABI last.kept),last.df.trans dU,
      fun sub => (congrArg (fun x : Value => (x.get 64).setWidth 32) (last.token sub)).trans (token sub),allWrites⟩

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
