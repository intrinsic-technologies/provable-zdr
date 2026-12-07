import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry.Walk
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry.Call
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Entry
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseSites.Post

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs
open Musl.Stdio Img Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointReadObligations Llama2c.ReadCheckpoint.CheckpointSiteStages
open Llama2c.ReadCheckpoint.CheckpointEntryStages
open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck Mallocng.ScratchDepth.Interior
open FcloseSites

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem closeEntry (rules : LocalRules) (l : Launch) (D : Nat)
    (cont : Continues l closedEntryAt (ReaderBudget.b17 D)) :
    Continues l toldEntryAt (ReaderBudget.b16 l D) := by
  rintro ds x t ⟨ds0, H0, p, pages, out, rfl, atX, fo, _, _, owner, ctx, apart,
      history, slotEq, lay, path, parsed, src⟩
  have site := ctx (history _ (.refl _))
  obtain ⟨w, step, move⟩ := fcloseCall out.values out.store [] site.size site.push
  rw [Thread.enterFn_of_func Fclose.lookup, Thread.enter_of_func Fclose.lookup] at step
  let n : Nat := max 1 ((Fn.read_checkpoint.counts 16).length - 0)
  have walk : CountedWalk n (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store [])
      (Entered w (closeStore out.values out.store)) := by
    apply CountedWalk.ofBlock (StepsN.of_blockStep (F := Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step) rfl
    · change 0 + max 1 ((Fn.read_checkpoint.counts 16).length - 0) ≤ (Fn.read_checkpoint.counts 16).length
      decide +kernel
    · exact CheckpointNative.Locality.read_checkpoint.blocks 16 _ rfl
    · check_file_body Fn.read_checkpoint.b16
  have fr := atX.frame
  have first : AtPrefixVM l ds ds x (block 16 (Fn.read_checkpoint.b16 place_read_checkpoint) out.values out.store []) :=
    ⟨List.prefix_refl _, fr.ex, fr.at_, fun _ lo _ lt => (Nat.not_lt_of_ge lo.length_le lt).elim,
      atX.agrees, atX.running, atX.only, fr.physical.1, fr.physical.2, fr.kernel⟩
  have nLe : n ≤ 64 := by dsimp only [n]; decide +kernel
  apply ReaderGame.weaken (b := ReaderBudget.fclose l D + n) _ (by unfold ReaderBudget.b16; omega)
  apply walkGame (mk := Entered w) (fun _ => rfl) (fun _ _ _ _ _ => rfl) _
    (show WalkPoint l ds (Entered w) (closeStore out.values out.store) n x from ⟨ds, _, _, first, walk, .refl _⟩)
  intro q y m vm elapsed
  obtain ⟨pref, ex, atY, no, ag, run, only, phys, pipe, kernel⟩ := vm
  have st : m = y.machine.external := (running_relation ag run).store
  have st0 : out.store = x.machine.external := (running_relation atX.agrees atX.running).store
  have writes := closeFrame out.values out.store
  have within_ : ∀ r ∈ closeWrites out.values,
      ((readerSp l ds0 - 96).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 - 48).toNat) ∨
      ((readerSp l ds0 + 104).toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (readerSp l ds0 + 392).toNat) := by
    intro r hr
    have low := fr.statics.floor
    have high : (readerSp l ds0).toNat ≤ 2 ^ 47 := Nat.le_trans fr.statics.top (by decide)
    rcases List.mem_cons.mp hr with rfl | hr
    · right
      change _ ≤ (word out.values 13).toNat ∧ (word out.values 13).toNat + 8 ≤ _
      rw [lay.2.2.1]
      simp only [BitVec.toNat_add]
      change ((readerSp l ds0).toNat + 104) % 2 ^ 64 ≤ ((readerSp l ds0).toNat + 384) % 2 ^ 64 ∧
        ((readerSp l ds0).toNat + 384) % 2 ^ 64 + 8 ≤ ((readerSp l ds0).toNat + 392) % 2 ^ 64
      omega
    · obtain rfl := List.mem_singleton.mp hr
      left
      change _ ≤ (slot out.values).toNat ∧ (slot out.values).toNat + 8 ≤ _
      rw [slotEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 96 ≤ _; omega)),
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ _; omega))]
      change (readerSp l ds0).toNat - 96 ≤ (readerSp l ds0).toNat - 96 ∧
        (readerSp l ds0).toNat - 96 + 8 ≤ (readerSp l ds0).toNat - 48
      omega
  have cert := rules.ofKeptBytesGlobal l fr (st0 ▸ writes) (fun r h => Or.inr (within_ r h))
    (st0 ▸ st ▸ elapsed) pref ex atY no ⟨phys, pipe⟩ kernel
  obtain ⟨m₁, h₁, e₁⟩ := beforeStore elapsed (slot out.values) 0x402083 rfl
  obtain ⟨m₀, h₀, e₀⟩ := beforeStore h₁ (word out.values 13) (word out.values 0) rfl
  let out' : Fdopen.Out := {out with store := m₀}
  have told := history _ h₀
  have site' := ctx told
  let a := checkpointFileContextWith (closeCall out' w) l.ports.model p.a.E p.J p.a.tp (reg (atPrefix l ds0) .rdi)
  have meq : a.caller.mem = m := by rw [e₁, e₀]
  have ent : Thread.enterFn image "fclose" w y.machine.external (frames 17 0x402083 []) = some (Entered w m) := by
    rw [← st, Thread.enterFn_of_func Fclose.lookup, Thread.enter_of_func Fclose.lookup]; rfl
  have entry : CallEntry l "fclose" w q y (Entered w m) (frames 17 0x402083 []) := ⟨ent, ex, atY, ag, run, only, ⟨phys, pipe⟩, kernel⟩
  have pre : (Fclose.Timer.spec l.tid).pre a w y.machine.external :=
    ⟨⟨rfl, (meq.trans st).symm⟩, (congrArg KernelData.current (meq.trans st)).trans run.current, (site'.admits w move).2.1⟩
  have ⟨_, _, hfo⟩ := fo
  have rsp := move.2.1.trans slotEq
  have fileEq : Fclose.fp a.caller = word p.mid.values 0 := move.1.trans (toldFile (out := out') told)
  have context : ReaderFcloseContext l ds0 (word p.mid.values 0) p.J a :=
    ⟨rsp, rfl, rfl, fileEq, by change p.a.E = _; rw [hfo]; rfl, rfl,
      by change p.a.tp = _; rw [hfo]; rfl, rfl, rfl, fileEq⟩
  have regEntry : ReaderCallEntry l ds0 w := ⟨rsp,
    (congrArg (Value.get 64) (move.2.2.get 53 (by decide) (by decide))).trans lay.2.2.2.2.2.1⟩
  have pc : a.caller.ret = 0x402083 := by
    change memLoad (memStore _ (slot out.values) (0x402083 : Ptr)) (word w 4) 64 = _
    rw [move.2.1]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ ((writable_memStore_iff _).mpr site'.push)
  exact fcloseGame rules cert.1 entry pre context regEntry pc
    (cert.2.1 (st0 ▸ pathAt_iff_extra.mp path)) apart (cert.2.2 (st0 ▸ lay.sentinels')) owner
    (fun post frame' extra' sent' ag' run' only' =>
      cont _ _ _ (buildClosedEntry atX fo ctx history slotEq lay parsed src
        h₀ move post frame' extra' sent' ag' run' only'))

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseEntry
