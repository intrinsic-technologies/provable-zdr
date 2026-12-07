import ProvableZdr.Gate.Proof.Machine.EngineForkHistory
import ProvableZdr.Gate.Contracts.Boot.Resources
import ProvableZdr.Gate.Contracts.Launch.Weights
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Llama2c.Deploy.Admitted
import ProvableZdr.Gate.LinuxLemmas.Deploy

namespace ProvableZdr.Gate.Proof.ChildFds
open Spec Spec.Gate LinuxUser Contracts.Reply

/-- The request and authenticated model bytes that the monitor had consumed
when this fork returned. Input read after the fork may extend the same stream. -/
def ForkRequest (h : List Edge) (i : Nat) (req weights : ByteArray) : Prop :=
  ∃ ghost keys cs kw afterLoad afterWeights,
    (∀ X, ∃ R, records (readsOf installed h ++ X) = cs ++ R) ∧
    (∀ sk, ghost = some sk → Wit h sk) ∧ Loaded ghost kw keys cs afterLoad ∧
    (∀ R, chunkLoop kw keys chunkCount (afterLoad ++ R) = some (afterWeights ++ R,weights)) ∧
    ∀ R, RequestPath keys i 0 (afterWeights ++ R) req

private theorem boot_at_head {h s} (reach : Reached installed h s) :
    ∃ b, BootOk installed gateElf b ∧ sBoot installed gateElf b = some ((h.head?.map Edge.before).getD s) := by
  induction reach with
  | boot ok loaded => exact ⟨_,ok,loaded⟩
  | @snoc h s d u es _ step ih =>
    obtain ⟨b,valid,origin⟩ := ih
    refine ⟨b,valid,?_⟩
    cases h <;> exact origin

/-- A reference launch at a pending child's *own* recorded fork. The selected
exec handler may choose a different valid layout; `InstalledEngine.launch`
transports this certificate to its actual loader choice. -/
theorem engine_read_reference {h s w tid} (inv : Invariant installed h s w)
    (outstanding : outstandingChild h = some tid) :
    ∃ b req weights reference, BootOk installed gateElf b ∧
      sBoot installed gateElf b = some ((h.head?.map Edge.before).getD s) ∧
      (∃ pre fork tail i q args n, h = pre ++ fork :: tail ∧ fork.call = some ⟨pid1,57,args,some n⟩ ∧
        0 < n ∧ tid = ⟨n.toNat⟩ ∧ (monAt installed (pre ++ [fork])).active = some i ∧
        (monAt installed (pre ++ [fork])).attempts[i]? = some q ∧ q.child = some tid ∧
        outstandingChild pre ≠ some tid ∧
        (∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid) ∧
        ForkRequest (pre ++ [fork]) i req weights) ∧
      weights.toList = Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen) ∧
      Llama2c.LaunchFor engineElf reference tid (Llama2c.deployment b.limits
        (withWeights (bootRoot gateElf b.minor) (weights.toList.drop Llama2c.hdrLen))
        (promptField req 0).toList (promptField req 512).toList)
        b.limits (weights.toList.drop Llama2c.hdrLen) (promptField req 0).toList
        (promptField req 512).toList soloPorts := by
  obtain ⟨lo,hi,pre,fork,tail,i,q,args,n,cut,called,positive,pid,active,record,child,born,live⟩ :=
    engine_fork_origin inv outstanding
  let archived := pre ++ [fork]
  have idx : i < (cutMon archived).attempts.size := (Array.getElem?_eq_some_iff.mp record).1
  obtain ⟨ghost,keys,cs,consumed,witness,kw,afterLoad,afterWeights,weights,loaded,loop,⟨req,path⟩,_⟩ :=
    (monInv_all archived).2 i idx
  have data := loop []
  simp only [List.append_nil] at data
  obtain ⟨header,body⟩ := launch_weights_of_loop data
  obtain ⟨b,boot,origin⟩ := boot_at_head inv.reached
  obtain ⟨complete,minor⟩ := boot_resources boot
  obtain ⟨reference,certified⟩ := Llama2c.Deploy.Admitted.deployment_ok b.limits b.minor _ _ _ tid complete
    (LinuxLemmas.bootOk_installed_cpuUnlimited boot) body
    (launch_prompt_field req 0) (launch_prompt_field req 512) lo hi minor.1 minor.2
  exact ⟨b,req,weights,reference,boot,origin,
    ⟨pre,fork,tail,i,q,args,n,cut,called,positive,pid,active,record,child,born,live,
      ghost,keys,cs,kw,afterLoad,afterWeights,consumed,witness,loaded,loop,path⟩,header,certified⟩

end ProvableZdr.Gate.Proof.ChildFds
