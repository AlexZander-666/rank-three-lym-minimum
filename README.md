# Minimum LYM weight of maximal antichains of rank at most three

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology

For every integer n ≥ 10000, we determine the exact minimum over antichains of rank at most three that are maximal in the entire Boolean lattice. There is one orbit of minimizers for n congruent to 0 or 1 modulo four and two for n congruent to 2 or 3. The theorem and construction are on pages 1–2 of the [paper](paper/main.pdf).

- [LaTeX source](paper/main.tex) and [instructions for checking the proof](lean/README.md)
- [RankThree95.exact95](https://github.com/AlexZander-666/rank-three-lym-minimum/blob/7a5fd3267f06db7b8d649dee1b73ff69ab72fad5/lean/Main95.lean) proves [RankThree95.Exact95](https://github.com/AlexZander-666/rank-three-lym-minimum/blob/7a5fd3267f06db7b8d649dee1b73ff69ab72fad5/lean/Target95.lean).
- [Verification record](https://github.com/AlexZander-666/rank-three-lym-minimum/blob/8c26d2c7c7e6091b4ae589277b9348205438f4cb/evidence/run.json), [declaration types and axioms](https://github.com/AlexZander-666/rank-three-lym-minimum/blob/8c26d2c7c7e6091b4ae589277b9348205438f4cb/evidence/build.log) and [kernel replays](https://github.com/AlexZander-666/rank-three-lym-minimum/blob/8c26d2c7c7e6091b4ae589277b9348205438f4cb/evidence/kernel.log)

The Lean argument averages the neighborhood-cut inequality over all vertices. It discards a nonnegative internal-triangle contribution at the final comparison. These two choices give the same theorem as the paper. The local check rebuilt 24 project modules against pinned, previously compiled dependencies.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original proof code and scripts use the [MIT license](lean/LICENSE). Dependencies retain their respective licenses.
