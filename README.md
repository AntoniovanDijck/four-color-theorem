# Four colors are enough for every map

**This program can only say yes if the Four Color Theorem is true. It says yes.**

As far as I know, this is the first proof of the Four Color Theorem in Rattle. It follows earlier ones in Coq and Lean, [credited below](#credits).

![Cutting up a map that keeps its four colors, the 633 configurations, and the run that proves the theorem](docs/four-colors.gif)

**[Draw a map and try to break it](https://antoniovandijck.github.io/four-color-theorem/)** (nothing to install)

[![Try the map](https://img.shields.io/badge/try_it-draw_a_map-ef5b45)](https://antoniovandijck.github.io/four-color-theorem/)
[![Written in Rattle](https://img.shields.io/badge/written_in-Rattle-1c8c8a)](https://github.com/anthropics/rattle)
[![Configurations](https://img.shields.io/badge/configurations-633-f8c537)](proof/trees)
[![Declarations](https://img.shields.io/badge/checked_declarations-22%2C126-2f4bb0)](proof/logic)
[![License: MIT](https://img.shields.io/badge/license-MIT-12162b)](LICENSE)

The theorem took 124 years to prove, and it was the first famous one that needed a computer. That raised a question: why trust the program? Here the program itself is proved. It is written in [Rattle](https://github.com/anthropics/rattle), and this contract on its main function is checked for the compiled code:

```rust
fn main() -> u8
    ensures { result ≡ 0 → FourColorTheorem }
```

So if it ends with status 0, the theorem holds.

## Run it in four minutes

On Linux with an x86-64 processor that has AVX2:

```sh
curl -LO https://github.com/AntoniovanDijck/four-color-theorem/raw/main/download/fourcolor-linux-x86_64.tar.gz
tar xzf fourcolor-linux-x86_64.tar.gz
./fourcolor-linux-x86_64/run.sh
```

It took 3 minutes and 52 seconds on 4 cores (15 minutes of CPU time), and about 2 GB of memory. The download is 140 KB. This way you trust that the program was built from this code. To check that too, build it yourself.

## Check the proofs yourself

You need what [Rattle needs](https://github.com/anthropics/rattle/blob/main/rattle/README.md), and a clone of it at commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`. Building Rattle's compiler from source takes four to six hours.

```sh
./check.sh path/to/rattle
```

## What it proves

`FourColorTheorem` is the statement about maps in the real plane, whose regions are open and connected. It allows infinitely many regions. In Lean it reads `∀ m : PlaneMap, SimpleMap m → ColorableWith 4 m`, with the definitions in [`RealPlane.lean`](lean/FourColor/RealPlane.lean).

## How it works

```mermaid
flowchart LR
    C["Certificate<br>633 configurations, 7 scripts"] --> P["Proved Rattle program<br>checks every case"]
    P -->|status 0| S["The checks hold"]
    S --> B["Bridge<br>same checks as in the mathematics"]
    M["Mathematics<br>translated from Lean"] --> B
    B --> T["Four Color Theorem"]
```

1. **The program** ([`trees`](proof/trees), [`rules`](proof/rules)) checks that 633 configurations are reducible, and that seven scripts, for faces with 5 to 11 sides, show that one of them can't be avoided. Every function is proved to compute what its specification says.
2. **The mathematics** ([`logic`](proof/logic)) is translated from Lean to AnTT, the logic of Rattle: 22,126 declarations, which AnTT's kernel checks again. It says that if those checks succeed, the theorem holds.
3. **The bridge** ([`bridge`](proof/bridge)) proves that the specifications in step 1 are the checks in step 2.
4. **The main program** ([`fourcolor`](proof/fourcolor)) reads the certificate, runs the checks on up to 32 threads, and carries the contract above.

The certificate and its parser are not trusted. In a test, the program refused seven certificates with one mistake each, and the build refused four mistakes put into the checking code. `tools/bad.py` makes an eighth, `still-right`, which changes a step that configuration 1 doesn't need. The program accepts it, as it should.

## What you have to trust

- Rattle's compiler and proof checker, and the hardware that runs the program.
- Three axioms: excluded middle, the axiom of choice, and `ml.Base.Choice.eps`, a fixed choice function. That one exists by the axiom of choice (`eps_exists` in [`Choice.antt`](proof/logic/src/Base/Choice.antt)).
- That the statement says what you think it does. The translator from Lean needs no trust for the proof, only for reading the statement in Lean instead of AnTT.

## Questions

**Is this a new proof?** No. The argument is from 1997. New here is that a compiled program carries the theorem in its contract, so that running it finishes the proof.

**What are the 633 configurations?** Pieces of a map that can't be in a smallest map that needs five colors: if the map gets smaller there and can then be colored, the whole map can be colored too. The seven scripts show that such a smallest map would have to contain one of them. So there is none. You can [look at all of them](https://antoniovandijck.github.io/four-color-theorem/).

**Why does it have to run at all?** The proof has far too many cases to go through by hand. The build proves that the program's checks imply the theorem. The run does the checks.

**What if the certificate is wrong?** Then the program ends with another status, and you learn nothing about the theorem. It can't end with status 0 by mistake, unless something in the list above is broken.

**Does it color my map?** No. It proves that a coloring exists. The page colors maps with a search in ordinary JavaScript, which is not proved.

**Does it run on a Mac or on Windows?** The download is for Linux only. The page works everywhere.

## Credits

This is a new way to run and check a known proof, not a new proof.

- Neil Robertson, Daniel Sanders, Paul Seymour and Robin Thomas found this proof (1997), after Kenneth Appel and Wolfgang Haken's first one (1976).
- Georges Gonthier and Benjamin Werner formalized it in [Coq](https://github.com/rocq-community/fourcolor) (CeCILL-B). The configurations and scripts are data from their work.
- Chris Emery's [Lean 4 port](https://github.com/corun1024/4ct) (MIT) is the source of the translated mathematics. `lean/` is a copy, with the files in `lean/FourColor/Twin` added.
- The mathematics uses [Mathlib](https://github.com/leanprover-community/mathlib4) (Apache 2.0), translated with the tool that comes with Rattle (Apache 2.0).

## Folders

`proof/` is what gets built. `download/` holds the built program with its certificate. `docs/` is the interactive page. `tools/` makes the certificate, altered ones and the drawings. `translate/` holds the scripts for the translation and the bridge; they record how those files were made and need paths set by hand.
