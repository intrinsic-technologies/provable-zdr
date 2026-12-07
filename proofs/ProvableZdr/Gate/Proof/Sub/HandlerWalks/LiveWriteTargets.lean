import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveWriteFile
import ProvableZdr.Gate.Proof.Machine.Extra.OpenPipeResume

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000


/-- The shared retry proof handles both passes of a pipe write. -/
theorem pf_pipePass f opened id buffers count written first :
    Walk.Act PipeFrame ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      f opened id buffers count written first) := fun {ctx _ _} ran =>
  Extra.OpenPipe.streamFrame ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
    ProvableZdr.Gate.Proof.Quiet.Retry.Streams.writePass) (base := ctx.kernel)
    f opened id buffers count written first (.fields (.refl _) (.refl _)) ran)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_pipePass _ _ _ _ _ _ _))

theorem pf_pipeWrite f opened id buffer count : Walk.Act PipeFrame (Pipe.write f opened id buffer count) :=
  Walk.Act.of_from fun _ => by unfold Pipe.write; repeat' jwalk

theorem pf_pipeVectorWrite f opened id vec count : Walk.Act PipeFrame (Pipe.vector f opened id vec count true) :=
  Walk.Act.of_from fun _ => by unfold Pipe.vector; simp -zeta only [↓reduceIte]; repeat' jwalk

private theorem raiseEventfd (k : KernelData) (id : OpenFileId) (f : OpenFile)
    (value : LinuxUser.Eventfd.State) : PipeFrame k (k.raiseEventfdCounter id f value) := by
  have edit := PipeFrame.insertPlain k id {f with target := .eventfd value} (fun _ => by nofun)
  unfold KernelData.raiseEventfdCounter
  dsimp only
  split
  · exact edit.trans (PipeFrame.consumeEventfdCounter _ _)
  · exact edit.trans (PipeFrame.notifyReady _ _ _)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); exact raiseEventfd _ _ _ _))

set_option maxHeartbeats 800000 in
theorem pf_eventfdWrite file opened state buffer count :
    Walk.Act PipeFrame (Eventfd.write file opened state buffer count) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.write; repeat' jwalk

set_option maxHeartbeats 8000000 in
theorem pf_writeFile {k kernel : KernelData} {table : FileTable} (hk : PipeFrame k kernel)
    (d : Files.DescriptorContext kernel table) (space buffer count) :
    From PipeFrame k (Files.Write.executeFile d space buffer count) := by
  unfold Files.Write.executeFile
  repeat' jwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine pf_writeFile (by assumption) _ _ _ _)

set_option maxHeartbeats 4000000 in
theorem pf_writevChoice {kernel : KernelData} {table : FileTable}
    (c : Files.Writev.FileTarget.Context kernel table) :
    Walk.Act PipeFrame (Files.Writev.Choice.read kernel (.file c)) := by
  unfold Files.Writev.Choice.read Files.Writev.FileTarget.Choice.read
  show Walk.Act (α := Files.Writev.FileTarget.Choice kernel c) PipeFrame _
  exact Walk.Act.of_from fun _ => by repeat' jwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_writevChoice _))

set_option maxHeartbeats 8000000 in
theorem pf_writevFile {k kernel : KernelData} {table : FileTable} (hk : PipeFrame k kernel)
    (d : Files.DescriptorContext kernel table) (space vector count) :
    From PipeFrame k (Files.Writev.executeFile d space vector count) := by
  unfold Files.Writev.executeFile
  repeat' jwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine pf_writevFile (by assumption) _ _ _ _)


private theorem ttyWriteEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Write.TtyTarget.Context kernel table) (choice : Files.Write.Choice kernel (.tty c)) :
    PipeFrame kernel (Files.Write.effect kernel (.tty c) choice).kernel := by
  cases choice <;> first
    | exact PipeFrame.same
    | (show PipeFrame kernel (if _ then _ else _ : Syscalls.Effect).kernel
       split <;> exact PipeFrame.same)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| with_reducible exact ttyWriteEffect _ _)

set_option maxHeartbeats 4000000 in
theorem pf_writeTty {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t target access space buffer count :
    From PipeFrame k (Files.Write.executeTty d t target access space buffer count) := by
  unfold Files.Write.executeTty
  repeat' jwalk

private theorem ttyWritevEffect {kernel : KernelData} {table : FileTable}
    (c : Files.Writev.TtyTarget.Context kernel table) (choice : Files.Writev.Choice kernel (.tty c)) :
    PipeFrame kernel (Files.Writev.effect kernel (.tty c) choice).kernel := by
  cases choice <;> first
    | exact PipeFrame.same
    | (show PipeFrame kernel (if _ then _ else _ : Syscalls.Effect).kernel
       split <;> exact PipeFrame.same)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| with_reducible exact ttyWritevEffect _ _)

set_option maxHeartbeats 4000000 in
theorem pf_writevTty {k kernel : KernelData} (hk : PipeFrame k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t target access space vector count :
    From PipeFrame k (Files.Writev.executeTty d t target access space vector count) := by
  unfold Files.Writev.executeTty
  repeat' jwalk

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
