import ProvableZdr.Llama2c.Basic.Common

namespace ProvableZdr.Llama2c.ChatLoop.ForwardSite
open X86Proofs.VM Img.Fn.chat

theorem lookup : Img.image.func "chat"=some (ir Img.place_chat) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨fn,Img.place_chat⟩) (i:=Img.entries.findIdx (fun e => e.fn.name=="chat")) rfl

end ProvableZdr.Llama2c.ChatLoop.ForwardSite
