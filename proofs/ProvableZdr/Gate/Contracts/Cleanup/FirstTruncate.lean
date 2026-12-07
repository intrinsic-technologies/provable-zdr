import ProvableZdr.Gate.Contracts.Cleanup.Monitor

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- An open at a pre-cleanup phase first executes the monitor's fatal input.
The same open then processes the truncation result. This includes an interrupted
outgoing frame, whose pending input bytes are discarded on terminal entry. -/
theorem observe_first_truncate {model : Model} {a : Monitor} {e : Edge}
    {args : Syscalls.RawArguments} {n : Int}
    (stream : e.events.filterMap model.vsock.output = []) (nsm : model.nsm.observe e = ([],[]))
    (call : e.call = some ⟨pid1,2,args,some n⟩) (flags : args.arg2 = 0x80201)
    (first : a.session.phase ≠ .truncating) (retry : a.session.phase ≠ .retryTruncate)
    (paused : a.session.phase ≠ .paused) :
    let start : Monitor := {a with session := {a.session with
      phase := .truncating
      pending := .empty
      actions := a.session.actions ++ #[.closeRequestFds,.truncateModel]}}
    observe model a e = observe model start e := by
  obtain ⟨⟨life,ph,bytes,acts⟩,active,attempts,pos,sent,file,attempted,remaining,killed,valid⟩ := a
  dsimp only at first retry paused ⊢
  cases ph <;> first | contradiction | (simp [observe,call,stream,nsm,flags,Id.run,bind,pure,forIn]; rfl)

end ProvableZdr.Gate.Proof.Cleanup
