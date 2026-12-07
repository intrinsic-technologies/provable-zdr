# llama2.c, verbatim

These files are copied byte for byte from https://github.com/karpathy/llama2.c at commit
`350e04fe35433e6d2941dce5a1f53308f87058eb` (2024-05-29). They are not modified. MIT licence
(`LICENSE`).

| File | SHA-256 |
|---|---|
| `runq.c` | `ba9cc681afca79f994f815dfeffc4a61c5b3ca8c5d4d4dcb75c8d375856ba548` |
| `run.c` | `9c4f2d5c6ae01b71726d1cc37530d71e60bff0ec7cc012565f16a43c1ca658bd` |
| `LICENSE` | `e87b912002f04cdfa837eaf7f70548ab79b9cb62a285495edf575f3da875aec4` |
| `tokenizer.bin` | `50a52ef822ee9e83de5ce9d0be0a025a773d019437f58b5ff9dcafb063ece361` |

`runq.c` is the engine. `run.c` is kept for comparison only. `tokenizer.bin` is the Llama 2
SentencePiece vocabulary (32,000 tokens) in llama2.c's format.

Check: `sha256sum -c` against the table, or `git -C <llama2.c clone> show 350e04f:runq.c | sha256sum`.
