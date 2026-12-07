import ProvableZdr.Spec.Gate.BootTests

namespace ProvableZdr.Spec.Gate.LoaderDeathTests
open LinuxUser LinuxUserPrelude

private def child : Tid := ⟨2⟩
private def path : ByteArray := "/engine".toUTF8.push 0
private def data : BackingStore :=
  path.toList.zipIdx.foldl (fun store (b, i) => store.write 0 i b) { nextPage := 1 }
private def ctx := ((Machine.ThreadContext.capture (Machine.initialState P {})).set .rax 59).set .rdi 4096
private def before : KernelState := Id.run do
  let empty := Machine.initialState P {}
  let task : Task := { process := child.toProcessId, phase := .syscall ⟨ctx⟩ }
  let space := ({} : AddressSpace).mapPages 1 0 1 {read := true}
  let kernel : KernelData := {
    current := some child
    tasks := empty.external.tasks.insert child task
    spaces := empty.external.spaces.insert ⟨0⟩ space
    backing := data
  }
  return {empty with external := kernel}

private def edge : Edge := ⟨before, .reply [], before,
  [.execLoaderDeath child.toProcessId 4, .exit child.toProcessId (.killed Signal.SIGSEGV false)]⟩
private def observation : Trace := ⟨[edge, edge], none⟩
private def attempt : Attempt where
  beginAt := 0
  releaseSleep := true
  drained := true
  marker := some .empty
  child := some child
  waited := some 11

/- The concrete predicate witness from the second statement review, on the observation domain
used by its vacuity example. The ordinary SIGSEGV exit alone cannot discharge the obligation. -/
#guard decide (LoaderDeathFor observation attempt)
#guard !decide (LoaderDeathFor observation {attempt with child := some ⟨3⟩})
#guard !decide (LoaderDeathFor observation {attempt with output := octets [1]})

private def ordinary : Edge := {edge with events := [.exit child.toProcessId (.killed Signal.SIGSEGV false)]}
#guard !decide (LoaderDeathFor ⟨[ordinary, ordinary], none⟩ attempt)

#guard ProvableZdr.Spec.Gate.Tests.fatalLoaderReply

end ProvableZdr.Spec.Gate.LoaderDeathTests
