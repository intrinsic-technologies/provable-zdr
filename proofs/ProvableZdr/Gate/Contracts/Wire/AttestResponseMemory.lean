import ProvableZdr.Gate.Contracts.Wire.AttestIoctlCopies
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude

/-- The observer reads the measured raw header from the issuing process's
address space, including when the process is stopped in its ioctl. -/
theorem attest_observed_raw_header {h s w} (inv : Invariant installed h s w)
    (stored : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!) :
    memory s pid1 0x447a50 32 = some (octets attestRawHeader) := by
  obtain ⟨task,found,_⟩ := inv.endpoint.pid1Process.task
  have layout := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,sp,_,vm,_⟩ := layout.source
  have space : s.external.space? task.space = some sp := by rw [layout.taskSpace _ found]; exact vm
  have user : ∀ j : Fin 32, AddressSpace.isUserAddress (0x447a50+j.val) = true := by decide
  have full : (sp.readPrefix s.external.backing .read 0x447a50 32).bytes = attestRawHeader := by
    apply (Crypto.readPrefix_bytes attestRawHeader 0x447a50).mpr
    intro j
    have atByte := stored j
    exact ⟨user j,by simpa [Control.gateByte,found,space,user j,getElem!_pos attestRawHeader j.val j.isLt] using atByte⟩
  simp [memory,found,space,full,guard,show attestRawHeader.length = 32 from rfl]

/-- The copied byte count and the response bytes in the post-state suffice
for an exact response observation. The descriptor resolves in the caller's
file table. The buffer address, capacity and disjointness follow from the
measured raw header, including for a zero-length document. -/
theorem attest_observed_response {h s w u events result file copied request} {args : Syscalls.RawArguments}
    (inv : Invariant installed h s w) (response : List UInt8) (size : response.length ≤ 12288)
    (raw : ∀ j : Fin 32, Control.gateByte s (0x447a50+j.val) = some attestRawHeader[j.val]!)
    (submitted : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests.push request)
    (call : (Edge.mk s (.reply (ioctlSuccessAnswers response)) u events).call = some ⟨pid1,16,args,result⟩)
    (success : result = some 0) (command : args.arg2.setWidth 32 = 0xc0200a00) (addr : args.arg3 = 0x447a50)
    (fd : descriptorFile? s pid1 (args.arg1.setWidth 32).toNat = some file)
    (device : file.target = .driver (.nsm 2))
    (header : memory u pid1 0x447a50 32 = some copied)
    (count : little (copied.extract 24 32) = response.length)
    (buffer : memory u pid1 0x44e040 response.length = some (octets response)) :
    installed.nsm.observe ⟨s,.reply (ioctlSuccessAnswers response),u,events⟩ = ([octets request],[octets response]) := by
  subst result
  let e : Edge := ⟨s,.reply (ioctlSuccessAnswers response),u,events⟩
  have log : (u.external.drivers.nsmRequests.extract s.external.drivers.nsmRequests.size u.external.drivers.nsmRequests.size).toList.map octets =
      [octets request] := by simp [submitted,Array.extract_push,Nat.not_succ_le_self]
  have opened : e.callFile ⟨pid1,16,args,some 0⟩ = some file := fd
  have original := attest_observed_raw_header inv raw
  have ptr : little ((octets attestRawHeader).extract 16 24) = 0x44e040 := by decide +kernel
  have room : little ((octets attestRawHeader).extract 24 32) = 12288 := by decide +kernel
  change ((nsmAPI.get (by decide)).observe e) = _
  have atEdge : e.call = some ⟨pid1,16,args,some 0⟩ := call
  have staged : (e.after.external.drivers.nsmRequests.extract e.before.external.drivers.nsmRequests.size
      e.after.external.drivers.nsmRequests.size).toList.map octets = [octets request] := log
  have decision : e.decision = .reply (ioctlSuccessAnswers response) := rfl
  have input : memory e.before pid1 0x447a50 32 = some (octets attestRawHeader) := original
  have output : memory e.after pid1 0x447a50 32 = some copied := header
  have bsSize : (octets response).size = response.length  := by change response.toArray.size = response.length; simp
  have atBuffer : memory e.after pid1 0x44e040 response.length = some (octets response) := buffer
  have deviceEq : (OpenTarget.driver (.nsm 2) == OpenTarget.driver (.nsm 2)) = true := rfl
  simp only [nsmAPI,Option.get_some,staged,decision,List.isEmpty_cons,Bool.not_false,guard,atEdge,opened,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,command,device,addr]
  simp [Nsm.NSM_IOCTL_RAW,opened,device,deviceEq,input,output,ptr,room,count,
    ioctlSuccessAnswers,List.findSome?,bsSize,size,atBuffer]

end ProvableZdr.Gate.Contracts.Wire
