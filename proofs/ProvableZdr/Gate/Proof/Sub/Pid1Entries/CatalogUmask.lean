import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogSingletons
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogCalls
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogExec
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogScalarIO
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogReadv
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.CatalogWritev

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open LinuxUser

/-- Every surviving filesystem context retains its predicate through the twelve
catalog handlers. In particular the boot umask survives these dispatches. -/
theorem catalog_rawRows {q : FsContext → Prop} : RawRows q catalogRows :=
  catalog_of_singletons (Catalog.read q) (Catalog.write q) (Catalog.mmap q)
    (Catalog.mprotect q) (Catalog.munmap q) (Catalog.brk q) (Catalog.ioctl q)
    (Catalog.readv q) (Catalog.writev q) (Catalog.connect q) (Catalog.execve q) (Catalog.prlimit q)

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
