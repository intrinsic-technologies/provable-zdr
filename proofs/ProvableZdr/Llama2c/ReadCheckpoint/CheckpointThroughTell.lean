import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointHeaderTrace
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSeekTell

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.Calls Mallocng Img.Fn.read_checkpoint

abbrev seekTellCost (b : Nat) := 64+(64+(80+((64+(58+(b+1)))+1)))
abbrev headerThroughTellCost (b : Nat) :=
  64+headerItemCost 4 (64+headerItemCost 28 (headerItemCost 1 (headerItemCost 4 (seekTellCost b))))

/-- A successful ftell is reached from this magic-word call by four further
    header reads and an EOF seek. The exact logs select the reported byte count. -/
def AfterHeaderTell {α : Type} (obs : KernelState → Decision → List α) (first : Call)
    (base : List α) (above : Nat) (initial : KernelState) (inode : FileId) (pages : ReadFileVector.Pages)
    (body : List UInt8) (a : Ftell.Activation) (beforeTell : List α) : Prop :=
  ∃ prior d group groupLog seekLog, HeaderReads obs first base above initial inode pages body 37 d prior ∧
    TimerItem d above initial inode pages body 37 ∧ LocalWord 28 d ∧ Fread.Timer.regularSpec.post d group groupLog ∧
    TellFromGroup group seekLog a ∧ beforeTell = (prior ++ callsObserved obs groupLog) ++ callsObserved obs seekLog

theorem TimerItem.headerThroughTell {K : Knows} {L : Lifting image K} {tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (stack : List (Frame KernelData))
    {first above initial id pages body tok o rs} (start : TimerItem first above initial id pages body 0)
    (files : Spec.Llama2c.Files initial tid body id tok) (loc : LocalWord 20 first)
    (cfg : ConfigRoom first (word first.args 12) above) (gs : Writable code first.mem 0x417324 4)
    (post : Fread.Timer.regularSpec.post first o rs) (task : CallsTaskEntry o.store tid)
    {Q : List α → Thread KernelData → Prop} {b : Nat}
    (short : ∀ prior d pos out log w, HeaderReads obs first acc above initial id pages body pos d prior →
      TimerItem d above initial id pages body pos → Fread.Timer.regularSpec.post d out log → CallsTaskEntry out.store tid →
      RegistersKeptBut [19] out.values w → word out.values 0 ≠ 1 →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs log) (block 24 (b24 place_read_checkpoint) w out.store stack))
    (next : ∀ (a : Ftell.Activation) out replies prior, AfterHeaderTell obs first acc above initial id pages body a prior →
      Ftell.Public.Timer.Ready a → a.desc.file.file = id → a.desc.file.openFile.offset = (Spec.Llama2c.ckptBytes body).length →
      a.desc.size = (Spec.Llama2c.ckptBytes body).length → field a.caller.mem (Ftell.fp a.caller) 16 64 = 0 →
      Ftell.Public.Timer.spec.post a out replies → CallsTaskEntry out.store tid →
      CallsSegment L tid obs Q b (prior ++ callsObserved obs replies) (block 16 (b16 place_read_checkpoint) out.values out.store stack)) :
    CallsSegment L tid obs Q (headerThroughTellCost b) (acc ++ callsObserved obs rs)
      (block 3 (b3 place_read_checkpoint) o.values o.store stack) := by
  apply start.headerTrace obs acc stack loc cfg post task
  · intro prior d pos out log w past item read here keep bad
    exact (short prior d pos out log w past item read here keep bad).mono (by unfold seekTellCost; omega)
  intro prior d group log past item word28 read here
  apply item.groupSeekTell obs _ stack files word28 read here (Musl.Stdio.Exit.writableOfSpace past.space.1 gs)
    (fun w => short prior d 37 group log w past item read here)
  intro a out replies seekLog sought
  exact next a out replies _ ⟨prior,d,group,log,seekLog,past,item,word28,read,sought,rfl⟩

end ProvableZdr.Llama2c.ReadCheckpoint
