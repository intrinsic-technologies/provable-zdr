import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.ReadPath

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Llama2c.ChatLoop Llama2c.Main.BuildTokenizerSampler Parts.Chat Parts.Chat.NativePrompt GuideGateway

/-- A bounded concrete execution together with the evidence needed to transport
    each of its instructions to the live VM. -/
def Walk (l : Launch) (B : Nat) (a b : Thread KernelData) : Prop :=
  ∃ n, n ≤ B ∧ StepsN Img.image n a b ∧ PurePath l a n

theorem Walk.steps {l B a b} (w : Walk l B a b) : StepsLe Img.image B a b := by
  obtain ⟨n,h,go,_⟩ := w
  exact ⟨n,h,go⟩

theorem Walk.mono {l A B a b} (w : Walk l A a b) (h : A ≤ B) : Walk l B a b := by
  obtain ⟨n,le,go,path⟩ := w
  exact ⟨n,Nat.le_trans le h,go,path⟩

theorem Walk.trans {l A B a b c} (x : Walk l A a b) (y : Walk l B b c) : Walk l (A+B) a c := by
  obtain ⟨n,hn,s,p⟩ := x
  obtain ⟨m,hm,t,q⟩ := y
  refine ⟨n+m,by omega,s.trans t,?_⟩
  intro i u v lt pre go
  by_cases early : i < n
  · exact p early pre go
  · exact q (by omega : i-n < m) (ReturnBlock.tail s (by omega) pre) go

theorem singleBlock {l B a b} (go : StepsLe Img.image B a b) (fn : a.fn = "chat")
    (stack : ChatStack a.stack) (length : a.index+B ≤ (Img.Fn.chat.counts a.label).length)
    (body : BodyKeeps a.cursor.body) (apart : Basic.Space.FilesApart a.cursor.store) : Walk l B a b := by
  obtain ⟨n,le,steps⟩ := go
  exact ⟨n,le,steps,chatBlock fn stack (by omega) body apart⟩

theorem resultWalk {l s v m st b} (stack : ChatStack st) (apart : Basic.Space.FilesApart m)
    (h : StepsLe Img.image 2 (Guide.LineCall.result s v m st) b) :
    Walk l 2 (Guide.LineCall.result s v m st) b := by
  apply singleBlock h rfl stack (by change 0+2 ≤ (Img.Fn.chat.counts s.readBack).length; cases s <;> decide) _ apart
  cases s <;> simp only [Guide.LineCall.result, Guide.LineCall.resultBody]
  · check_file_body Img.Fn.chat.b89
  · check_file_body Img.Fn.chat.b109
  · check_file_body Img.Fn.chat.b27

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
