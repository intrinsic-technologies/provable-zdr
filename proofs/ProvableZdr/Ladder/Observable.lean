import LinuxUser

/-!
# Observable behavior

What a run shows outside its process, read from the model's own records:

* `ttyWritten`: the bytes written to each tty, in order (`Tty.output`);
* `exitStatus?`: how the process ended (`Event.exit`);
* `FileSystemUnchanged`: whether the file system changed.
-/

namespace ProvableZdr.Ladder

open LinuxUser

/-- The bytes written to tty `id` between `initial` and `final`, in the order the writes
completed: its output past what it held in `initial`. A tty's output only grows, by writes. -/
def ttyWritten (initial final : KernelState) (id : TtyId) : List UInt8 :=
  let before := ((initial.external.tty? id).map (·.output.length)).getD 0
  (((final.external.tty? id).map (·.output)).getD []).drop before

/-- How a process ended, if `events` report it: the status of the first exit event. -/
def exitStatus? (events : List Event) : Option ExitStatus :=
  events.findSome? fun
    | .exit _ status => some status
    | _ => none

/-- The file system is unchanged: its tree, and every byte of the pages that hold file data. A
store through a mapping of a file can change those pages without changing the tree. -/
def FileSystemUnchanged (initial final : KernelState) : Prop :=
  final.external.fileSystem = initial.external.fileSystem ∧
    ∀ page ∈ initial.external.fileSystem.pages, ∀ offset, offset < BackingStore.pageSize →
      final.external.backing.read page offset = initial.external.backing.read page offset

end ProvableZdr.Ladder
