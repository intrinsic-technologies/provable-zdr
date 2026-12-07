import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry.Walk
namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Img Musl.Stdio Mallocng Mallocng.ScratchDepth.Interior Llama2c.Calls Llama2c.ReadCheckpoint FileReader
open Llama2c.ReadCheckpoint.CheckpointSiteStages Llama2c.ReadCheckpoint.CheckpointReadObligations

open ConfigSites Llama2c.Main.BuildTokenizerSampler.WriteCheck
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem blockWalk {b body v m u} (back : (Fn.read_checkpoint.ir place_read_checkpoint).blocks b = some body)
    (write : Llama2c.Main.BuildTokenizerSampler.BodyKeeps body)
    (positive : 0 < (Fn.read_checkpoint.counts b).length)
    (step : (block b body v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts b).length) (block b body v m []) u := by
  apply CountedWalk.ofBlock (StepsN.of_blockStep (F:=Fn.read_checkpoint.ir place_read_checkpoint) Llama2c.ReadCheckpoint.lookup step) rfl
  · change 0 + max 1 ((Fn.read_checkpoint.counts b).length-0) ≤ (Fn.read_checkpoint.counts b).length
    omega
  · exact CheckpointNative.Locality.read_checkpoint.blocks b _ back
  · exact write

theorem CountedWalk.trans {a b c n m} (h : CountedWalk n a b) (k : CountedWalk m b c) : CountedWalk (m+n) a c := by
  induction h with
  | done => exact k
  | next fn loc writes step rest ih => exact .next fn loc writes step (ih k)

theorem walk3 {v m u} (step : (block 3 (Fn.read_checkpoint.b3 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 3).length) (block 3 (Fn.read_checkpoint.b3 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b3) (by decide +kernel) step

theorem walk4 {v m u} (step : (block 4 (Fn.read_checkpoint.b4 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 4).length) (block 4 (Fn.read_checkpoint.b4 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b4) (by decide +kernel) step

theorem walk5 {v m u} (step : (block 5 (Fn.read_checkpoint.b5 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 5).length) (block 5 (Fn.read_checkpoint.b5 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b5) (by decide +kernel) step

theorem walk6 {v m u} (step : (block 6 (Fn.read_checkpoint.b6 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 6).length) (block 6 (Fn.read_checkpoint.b6 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b6) (by decide +kernel) step

theorem walk7 {v m u} (step : (block 7 (Fn.read_checkpoint.b7 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 7).length) (block 7 (Fn.read_checkpoint.b7 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b7) (by decide +kernel) step

theorem walk8 {v m u} (step : (block 8 (Fn.read_checkpoint.b8 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 8).length) (block 8 (Fn.read_checkpoint.b8 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b8) (by decide +kernel) step

theorem walk9 {v m u} (step : (block 9 (Fn.read_checkpoint.b9 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 9).length) (block 9 (Fn.read_checkpoint.b9 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b9) (by decide +kernel) step

theorem walk10 {v m u} (step : (block 10 (Fn.read_checkpoint.b10 place_read_checkpoint) v m []).blockStep image = .next u) :
    CountedWalk (max 1 (Fn.read_checkpoint.counts 10).length) (block 10 (Fn.read_checkpoint.b10 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b10) (by decide +kernel) step

theorem callWalk {w m i bi bj pc dst n} (site : HeaderCall w i bi bj pc dst n)
    (wr : Writable code m (slot w) 8) :
    ∃ args, FreadArgs dst (BitVec.ofNat 64 n) w args ∧
      CountedWalk (max 1 (Fn.read_checkpoint.counts i).length) (block i bi w m []) (readThread (i+1) pc args (memStore m (slot w) pc)) := by
  cases site with
  | version =>
    obtain ⟨args,path,move⟩ := fread5Call w m [] wr
    rw [enterRead] at path
    exact ⟨args,move,walk5 path⟩
  | config =>
    obtain ⟨args,path,move⟩ := fread8Call w m [] wr
    rw [enterRead] at path
    exact ⟨args,move,walk8 path⟩
  | classifier =>
    obtain ⟨args,path,move⟩ := fread10Call w m [] wr
    rw [enterRead] at path
    exact ⟨args,move,walk10 path⟩
  | group =>
    obtain ⟨args,path,move⟩ := fread12Call w m [] wr
    rw [enterRead] at path
    exact ⟨args,move,blockWalk rfl (by check_file_body Fn.read_checkpoint.b12) (by decide +kernel) path⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigEntry
