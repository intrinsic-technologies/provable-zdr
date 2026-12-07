import LinuxUser.Step

namespace ProvableZdr.Spec.Gate

/-- The loader committed exec of /engine (inode 4) for the request's child. -/
def loaderDeathEvent (event : LinuxUser.Event) (tid : LinuxUser.Tid) : Bool :=
  decide (event = .execLoaderDeath tid.toProcessId 4)

end ProvableZdr.Spec.Gate
