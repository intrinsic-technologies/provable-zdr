import ProvableZdr.Llama2c.Musl.Fmt.Print.WriteEdges

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- One record per real writer return in invocation order. A pad record's
padSpec.post contains its nested __fwritex call on one ASCII zero byte. -/
inductive WriterTrace (s : FileSink) (writer : CallsSpec true) (f : BitVec 64) : List Bytes → Transcript → Prop
  | nil : WriterTrace s writer f [] []
  | cons {kind : WriteAction} {ctx : (kind.spec s writer).Ctx} {d : Call} {bs o log chunks rest}
      (args : kind.bytes f bs d) (pre : (kind.spec s writer).pre ctx d.args d.mem)
      (post : (kind.spec s writer).post ctx o log) (tail_ : WriterTrace s writer f chunks rest) :
      WriterTrace s writer f (bs::chunks) (log++rest)

def ReturnTrace (s : FileSink) (writer : CallsSpec true) (f : BitVec 64) (chunks : List Bytes) (o : Output)
    (log : Transcript) := ∃ sent left, chunks=sent++left ∧ WriterTrace s writer f sent log ∧ (left=[] ∨ ¬clearFile f o.store)

def BeforeWrite (s : FileSink) (writer : CallsSpec true) (f : BitVec 64) (chunks : List Bytes) (bs : Bytes)
    (log : Transcript) := ∃ sent left, chunks=sent++(bs::left) ∧ WriterTrace s writer f sent log

theorem ReturnTrace.complete {s w f xs o log} (h : ReturnTrace s w f xs o log) (clear : clearFile f o.store) :
    WriterTrace s w f xs log := by
  obtain ⟨sent,left,rfl,trace,all_⟩ := h
  rcases all_ with rfl|bad
  · simpa using trace
  · exact (bad clear).elim

theorem ReturnTrace.cons {s w f xs o log kind ctx d bs mid rs}
    (arg : WriteAction.bytes f bs d kind) (pre : (kind.spec s w).pre ctx d.args d.mem)
    (post : (kind.spec s w).post ctx mid rs) (h : ReturnTrace s w f xs o log) :
    ReturnTrace s w f (bs::xs) o (rs++log) := by
  obtain ⟨sent,left,rfl,trace,stop⟩ := h
  exact ⟨bs::sent,left,rfl,.cons arg pre post trace,stop⟩

theorem BeforeWrite.cons {s w f xs x log kind ctx d bs mid rs}
    (arg : WriteAction.bytes f bs d kind) (pre : (kind.spec s w).pre ctx d.args d.mem)
    (post : (kind.spec s w).post ctx mid rs) (h : BeforeWrite s w f xs x log) :
    BeforeWrite s w f (bs::xs) x (rs++log) := by
  obtain ⟨sent,left,rfl,trace⟩ := h
  exact ⟨bs::sent,left,rfl,.cons arg pre post trace⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
