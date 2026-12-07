import ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites.Stages

namespace ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio Llama2c.ReadCheckpoint Llama2c.Main.BuildTokenizerSampler Llama2c.Main.BuildTokenizerSampler.WriteCheck

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem walk3 {v m u} (step : (block 3 (Fn.read_checkpoint.b3 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 3 (Fn.read_checkpoint.b3 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b3) (by decide +kernel) step

theorem walk4 {v m u} (step : (block 4 (Fn.read_checkpoint.b4 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 4 (Fn.read_checkpoint.b4 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b4) (by decide +kernel) step

theorem walk5 {v m u} (step : (block 5 (Fn.read_checkpoint.b5 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 5 (Fn.read_checkpoint.b5 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b5) (by decide +kernel) step

theorem walk6 {v m u} (step : (block 6 (Fn.read_checkpoint.b6 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 6 (Fn.read_checkpoint.b6 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b6) (by decide +kernel) step

theorem walk7 {v m u} (step : (block 7 (Fn.read_checkpoint.b7 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 7 (Fn.read_checkpoint.b7 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b7) (by decide +kernel) step

theorem walk8 {v m u} (step : (block 8 (Fn.read_checkpoint.b8 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 8 (Fn.read_checkpoint.b8 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b8) (by decide +kernel) step

theorem walk9 {v m u} (step : (block 9 (Fn.read_checkpoint.b9 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 9 (Fn.read_checkpoint.b9 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b9) (by decide +kernel) step

theorem walk10 {v m u} (step : (block 10 (Fn.read_checkpoint.b10 place_read_checkpoint) v m []).blockStep image = .next u) :
    ReaderWalk (block 10 (Fn.read_checkpoint.b10 place_read_checkpoint) v m []) u :=
  blockWalk rfl (by check_file_body Fn.read_checkpoint.b10) (by decide +kernel) step

theorem callWalk {w m i bi bj pc dst n} (site : HeaderCall w i bi bj pc dst n)
    (wr : Writable code m (slot w) 8) :
    ∃ args, FreadArgs dst (BitVec.ofNat 64 n) w args ∧
      ReaderWalk (block i bi w m []) (readThread (i+1) pc args (memStore m (slot w) pc)) := by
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

theorem testRegs {v w x changed} (a : RegistersKeptBut [19] v w)
    (b : RegistersKeptBut changed w x) (sub : ∀ i ∈ changed, i ∈ [2,19]) :
    RegistersKeptBut [2,19] v x := fun i hi =>
  (b i (fun h => hi (sub i h))).trans (a i (fun h => hi (List.mem_cons_of_mem 2 h)))

end ProvableZdr.Llama2c.Parts.Checkpoint.ConfigSites
