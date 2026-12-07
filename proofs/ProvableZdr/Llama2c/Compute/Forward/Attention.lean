import ProvableZdr.Llama2c.Compute.Forward.Buffer

namespace ProvableZdr.Llama2c.Compute.Forward.Attention
open ProvableZdr.Spec.Llama2c

def headSize := releaseConfig.dim / releaseConfig.nHeads
def kvDim := releaseConfig.dim * releaseConfig.nKvHeads / releaseConfig.nHeads
def cacheBytes := 4 * (releaseConfig.nLayers * releaseConfig.seqLen * kvDim)
def scoreBytes := 4 * (releaseConfig.nHeads * releaseConfig.seqLen)

def rowOffset (layer pos : Nat) := 4 * ((layer*releaseConfig.seqLen + pos)*kvDim)
def headOffset (head : Nat) := 4*(head*headSize)
def scoreOffset (head time : Nat) := 4*(head*releaseConfig.seqLen + time)

/-- The two cache-row copies in forward use seq_len as their stride even though chat stops at 512. -/
theorem cacheRow {layer pos : Nat} (l : layer < releaseConfig.nLayers) (p : pos < nSteps) :
    Fits (rowOffset layer pos) (4*kvDim) cacheBytes := by
  constructor
  · decide
  · dsimp [rowOffset,cacheBytes,kvDim,releaseConfig,nSteps] at *; omega

theorem headInRow {head : Nat} (h : head < releaseConfig.nHeads) :
    Fits (headOffset head) (4*headSize) (4*kvDim) := by
  constructor
  · decide
  · dsimp [headOffset,headSize,kvDim,releaseConfig] at *; omega

/-- One head of a previous cache row, covering the full key dot product or value accumulation. -/
theorem cachedHead {layer pos time head : Nat} (l : layer < releaseConfig.nLayers) (p : pos < nSteps)
    (t : time ≤ pos) (h : head < releaseConfig.nHeads) :
    Fits (rowOffset layer time + headOffset head) (4*headSize) cacheBytes :=
  (cacheRow l (Nat.lt_of_le_of_lt t p)).sub (headInRow h)

theorem scores {head pos : Nat} (h : head < releaseConfig.nHeads) (p : pos < nSteps) :
    Fits (scoreOffset head 0) (4*(pos+1)) scoreBytes := by
  constructor
  · omega
  · dsimp [scoreOffset,scoreBytes,releaseConfig,nSteps] at *; omega

theorem ropePair {pair : Nat} (h : pair < releaseConfig.dim / 2) :
    Fits (8*pair) 8 (4*releaseConfig.dim) := by
  constructor
  · decide
  · dsimp [releaseConfig] at *; omega

theorem embedding {token : Nat} (h : token < releaseConfig.vocabSize) :
    Fits (4*(token*releaseConfig.dim)) (4*releaseConfig.dim)
      (4*(releaseConfig.vocabSize*releaseConfig.dim)) := by
  constructor
  · decide
  · dsimp [releaseConfig] at *; omega

end ProvableZdr.Llama2c.Compute.Forward.Attention
