import ProvableZdr.Gate.Proof.Sub.Kept.ConfigRows
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ForkSource
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Prov.WordMemory

import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsHistoryBase
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsWordGid
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsWordUid

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1Stack.ClaimsJCopy
open KfSigkill KfSigkill.SessionRbxParts

private theorem transfers {h s w} (inv : Invariant installed h s w) (past : Past h) :
    PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (by
      intro e mem
      obtain ⟨pre,tail,cut⟩ := List.append_of_mem mem
      exact (past cut).machine)

private theorem issue {r : Row} (range : ConfigFd.Issue.InConfig r.Q) : SavedCopies.IssueBounds r.Q :=
  fun inv parts past on site step =>
    ConfigFd.Issue.cfgBounds_at_issue range inv ⟨parts,past,transfers inv past⟩ on site step

private def outputClear (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x44e020 ∨ 0x44e030 ≤ start)

private theorem outputs : ReleasePC.cryptoCalls.all (fun c => outputClear c.1) = true := by decide +kernel

private theorem crypto_clear {r : Row} (within : ∀ a, r.Q a → 0x44e020 ≤ a ∧ a < 0x44e030) {h w im e ret}
    (inv : Invariant installed h e.before w) (parts : Parts h e.before)
    (past : Past h) (call : CryptoCall im e ret) : ∀ a, r.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  have place : OutputInObject h e.before e.after im := by
    by_cases scalar : e.before.RIP = 0x401547
    · obtain ⟨s,d,u,es⟩ := e
      obtain ⟨i,dec,_⟩ := call.run
      change d = .run i at dec
      subst d
      exact placement_401547 inv call scalar
    · exact placement_of_parts inv parts past (transfers inv past) call scalar
  have checked := List.all_eq_true.mp outputs _ call.call
  change outputClear e.before.RIP.toNat = true at checked
  cases objEq : outputObject e.before.RIP.toNat with
  | none => simp [outputClear,objEq] at checked
  | some obj =>
    cases startEq : objStart obj with
    | none => simp [outputClear,objEq,startEq] at checked
    | some start =>
      have apart : start + obj.capacity ≤ 0x44e020 ∨ 0x44e030 ≤ start := by
        simpa [outputClear,objEq,startEq] using checked
      obtain ⟨base,atBase,bounds⟩ := place obj objEq
      have eq := objStart_at startEq atBase
      intro a atRow inside
      obtain ⟨lo,hi⟩ := within a atRow
      obtain ⟨lb,ub⟩ := bounds _ inside
      omega

private theorem calls {r : Row} (range : ConfigFd.Issue.InConfig r.Q)
    (within : ∀ a, r.Q a → 0x44e020 ≤ a ∧ a < 0x44e030) (p : Span) : CallMissesP r p where
  pending inv parts past call _ := by
    obtain ⟨_,found,phase⟩ := pendingSyscall_lookup call
    exact (SavedCopies.qWrites (issue range) inv parts past).pending _ _ found phase
  blocked inv parts past task entry wait found phase _ :=
    (parts.stop.pid1WaitArgs found phase).writeDisjoint
      ((SavedCopies.qWrites (issue range) inv parts past).blocked task entry wait found phase)
  crypto inv parts past call _ := crypto_clear within inv parts past call
private theorem at_fork {store next : Nat} {addr : BitVec 64}
    (closed : (row store next addr.toNat).closed = true)
    (lo : 0x44e020 ≤ addr.toNat) (hi : addr.toNat + 8 ≤ 0x44e030)
    (stores : ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP.toNat = store →
      Engine.step P s (.run i) = .next u es → memLoad u.external addr 64 = 65534 ∧ u.external = {s.external with backing := u.external.backing}) :
    Sub.ChildExecPath.ForkWordSrc addr.toNat 65534 := by
  intro h s w inv src sel pc
  let r := row store next addr.toNat
  have within (a) (ha : r.Q a) : 0x44e020 ≤ a ∧ a < 0x44e030 := by
    obtain ⟨b,mem,lb,ub⟩ := ha
    obtain rfl := List.mem_singleton.mp mem
    change addr.toNat ≤ a at lb
    change a < addr.toNat + 8 at ub
    omega
  have range : ConfigFd.Issue.InConfig r.Q := by
    intro a ha
    obtain ⟨lb,ub⟩ := within a ha
    exact ⟨by omega,by omega⟩
  have site : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400200,0x400216,[]⟩, List.mem_cons_of_mem _ (by decide),
      by change _ ≤ s.RIP.toNat; rw [pc]; decide, by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre,e,v,tail,i,cut,prior,dec,on,anch,_,bytes,_⟩ :=
    Row.holds_srcP r closed (by simp [r,row]) (fun p _ => calls range within p) (by simp [r,row])
      inv src _ (here_capture sel) site
  rcases anch with ⟨_,p,mem,lb,ub,_⟩ | ⟨p,empty,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ⟨write,kernel⟩ := stores prior on (Nat.le_antisymm ub lb) (anchor_step inv cut dec)
    have old := WordAt.of_bss_load (addr := addr) (val := 65534)
      prior.endpoint.refined.machine on kernel (by omega) (by omega) write
    refine ⟨old.1,old.2.1,fun j small => ?_⟩
    rw [bytes _ ⟨(addr.toNat,addr.toNat+8),by simp [r,row],by dsimp; omega,
      by change j < 8 at small; dsimp; omega⟩,old.2.2 j small]
    rfl
  · cases empty

/-- PID 1 passes the release GID 65534 through the measured CONFIG boot store to fork. -/
theorem gid_at_fork : Sub.ChildExecPath.ForkWordSrc 0x44e020 65534 := by
  apply at_fork (addr := 0x44e020) gid_closed (by decide) (by decide)
  intro h s w i u es inv sel pc step
  obtain ⟨eff,ext⟩ := Census.F400980P0.row400af4.step inv.endpoint.refined.machine sel
    (BitVec.eq_of_toNat_eq pc) step
  exact ⟨eff.writes,by rw [ext]⟩

/-- PID 1 passes the release UID 65534 through the measured CONFIG boot store to fork. -/
theorem uid_at_fork : Sub.ChildExecPath.ForkWordSrc 0x44e028 65534 := by
  apply at_fork (addr := 0x44e028) uid_closed (by decide) (by decide)
  intro h s w i u es inv sel pc step
  obtain ⟨eff,ext⟩ := Census.F400980P0.row400aff.step inv.endpoint.refined.machine sel
    (BitVec.eq_of_toNat_eq pc) step
  exact ⟨eff.writes,by rw [ext]⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra.ChildTrack Sub.ChildExecPath

/-- At the recorded fork reply, the child inherits the bytes of a known parent BSS
word even when the requesting task was suspended between issue and reply. -/
theorem word_at_birth {a value pre f tid p w} (word : ForkWordSrc a value)
    (inside : ∀ i < 8, Pid1BssAddress (a+i)) (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    Extra.taskBytes f.after tid a (Extra.leBytes 8 value) := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,_,nr,_⟩ := birth.2.2.2.1
  have saved := word_at_pending_fork_src word inv src call nr
  rcases fork_observation_origin seen rfl rfl with ⟨answers,dec,_⟩ | ⟨_,t,en,wait,_,found,blocked,_⟩
  · obtain ⟨s,d,u,es⟩ := f
    change d = .reply answers at dec
    subst d
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Fork ProvableZdr.Gate.Proof.Sub.ChildExecPath.copy_word)
      inv src step seen birth.2.1 saved inside
  · obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at blocked
    contradiction

/-- Both eight-byte ID words in the forked child's own address space. -/
theorem ids_at_birth {pre f tid p w} (inv : Invariant installed pre f.before w) (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    Extra.taskBytes f.after tid 0x44e020 (Extra.leBytes 8 65534) ∧
    Extra.taskBytes f.after tid 0x44e028 (Extra.leBytes 8 65534) := by
  exact ⟨word_at_birth gid_at_fork (by intro i hi; constructor <;> omega) inv src birth step,
    word_at_birth uid_at_fork (by intro i hi; constructor <;> omega) inv src birth step⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
