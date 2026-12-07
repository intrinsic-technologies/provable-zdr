import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecRead
import ProvableZdr.Spec.Llama2c.Statements

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs ExecIsolation

/-- execve derives its secure flag from the real and effective user and group
IDs. The credential cleanup at commit preserves all four IDs. -/
theorem exec_secure_of_credentials {v : ExecRead} {raw tid ip sp u} {l : Loader.Launch}
    {limits root sys user nrOpen} (holds : v.Holds raw tid ip sp u)
    (deployment : l = Llama2c.deployment limits root sys user nrOpen)
    (credentials : v.fresh.credentials = l.credentials) : v.launch.secure = l.secure := by
  subst l
  rw [holds.fresh] at credentials
  have uid := congrArg Credentials.uid credentials
  have euid := congrArg Credentials.euid credentials
  have gid := congrArg Credentials.gid credentials
  have egid := congrArg Credentials.egid credentials
  change v.task.credentials.uid = 65534 at uid
  change v.task.credentials.euid = 65534 at euid
  change v.task.credentials.gid = 65534 at gid
  change v.task.credentials.egid = 65534 at egid
  change (v.task.credentials.uid != v.task.credentials.euid || v.task.credentials.gid != v.task.credentials.egid) = false
  rw [uid,euid,gid,egid]
  rfl

end ProvableZdr.Gate.Proof.Sub.KfFields
