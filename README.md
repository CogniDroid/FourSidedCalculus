# FourSidedCalculus

These are my proofs in [Lean 4](https://lean-lang.org) for my document *Four-Sided Calculus: First Draft*.

The document asks whether negation has a half: a step that, done twice, gives negation. It builds a proof system in which such a step can act: a sequent has four sides instead of two, negation moves a formula two sides and the half-step moves it one. The proofs here cover the calculus itself, its translation into multiplicative linear logic on twice the atoms, cut-elimination through that translation, which small rules can link the two halves of the calculus, ties between the halves, and a mark for holding whose rule depends on the side.

Some results of the document are proved only by hand or checked by a computer search; the document says which. Lean checks what is stated here, not the readings around it.

## License

Apache License 2.0; see `LICENSE`.
