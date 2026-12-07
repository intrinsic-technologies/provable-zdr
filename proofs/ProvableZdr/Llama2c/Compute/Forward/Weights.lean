import ProvableZdr.Llama2c.Compute.Forward.Buffer

namespace ProvableZdr.Llama2c.Compute.Forward
open ProvableZdr.Spec.Llama2c

/-- Each Q8_0 family in the order in which memory_map_weights advances its pointer. -/
inductive Weight where
  | tokens | query | key | value | attentionOut | gate | down | up | classifier
  deriving DecidableEq

namespace Weight

def rows : Weight → Nat
  | .tokens | .classifier => releaseConfig.vocabSize
  | .gate | .up => releaseConfig.hiddenDim
  | _ => releaseConfig.dim

def cols : Weight → Nat
  | .down => releaseConfig.hiddenDim
  | _ => releaseConfig.dim

def layers : Weight → Nat
  | .tokens | .classifier => 1
  | _ => releaseConfig.nLayers

def values (f : Weight) := f.rows * f.cols
def tensorBytes (f : Weight) := q80Bytes releaseConfig.groupSize f.values
def bytes (f : Weight) := f.layers * f.tensorBytes

/-- Absolute byte offset from the beginning of the checkpoint, including its header. -/
def start (f : Weight) : Nat :=
  let order : List Weight := [.tokens, .query, .key, .value, .attentionOut, .gate, .down, .up, .classifier]
  hdrLen + 4 * ((2*releaseConfig.nLayers+1)*releaseConfig.dim) +
    ((order.takeWhile (· != f)).map bytes).sum

theorem mapped (f : Weight) : Fits f.start f.bytes ckptLen := by cases f <;> constructor <;> decide

theorem endOfClassifier : start .classifier + bytes .classifier = ckptLen := by decide

def tensor (f : Weight) (layer : Nat) := f.start + layer * f.tensorBytes

theorem tensorInFile (f : Weight) {layer : Nat} (valid : layer < f.layers) :
    Fits (f.tensor layer) f.tensorBytes ckptLen := by
  apply f.mapped.sub
  constructor
  · cases f <;> decide
  · have lim := Nat.mul_le_mul_right f.tensorBytes (Nat.succ_le_of_lt valid)
    simpa only [Nat.succ_mul, bytes] using lim

/-- The two 64-byte dot-product operands are assembled from four 16-byte loads. -/
def qGroup (f : Weight) (row group : Nat) := row*f.cols + 64*group
def scaleCell (f : Weight) (row group : Nat) := f.values + 4*(row*(f.cols/64) + group)

theorem qGroupInTensor (f : Weight) {row group : Nat} (r : row < f.rows) (g : group < f.cols/64) :
    Fits (f.qGroup row group) 64 f.tensorBytes := by
  cases f <;> constructor
  all_goals first | decide | (dsimp [qGroup, tensorBytes, q80Bytes, values, rows, cols, releaseConfig] at *; omega)

theorem scaleInTensor (f : Weight) {row group : Nat} (r : row < f.rows) (g : group < f.cols/64) :
    Fits (f.scaleCell row group) 4 f.tensorBytes := by
  cases f <;> constructor
  all_goals first | decide | (dsimp [scaleCell, tensorBytes, q80Bytes, values, rows, cols, releaseConfig] at *; omega)

/-- Both the int8 row groups and their corresponding float scales stay in the frozen mapping. -/
theorem groupInFile (f : Weight) {layer row group : Nat} (l : layer < f.layers)
    (r : row < f.rows) (g : group < f.cols/64) :
    Fits (f.tensor layer + f.qGroup row group) 64 ckptLen ∧
      Fits (f.tensor layer + f.scaleCell row group) 4 ckptLen :=
  ⟨(f.tensorInFile l).sub (f.qGroupInTensor r g), (f.tensorInFile l).sub (f.scaleInTensor r g)⟩

end Weight
end ProvableZdr.Llama2c.Compute.Forward
