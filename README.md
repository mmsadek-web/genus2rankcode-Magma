# genus2rankcode-Magma
This repository contains the Magma code accompanying Non-isotrivial genus two families with infinitely many fibers of unchanged rank by Mohammad Sadek and Mohamed Alaa Tawfik.

The file verify_g2.m constructs the matrices used in the 2-descent and checks that their nullities are 4, 5, and 6 for the three families. Families 1, 2, and 3 in the output correspond to $F_0$, $F_1$, and $F_2$ in the paper. The script also checks the coordinate changes, the conic and bisection identities, and the finite-field computations used in the proofs.

Running the script

From the directory containing verify_g2.m, run
magma -b verify_g2.m
A successful run ends with ALL MAGMA CHECKS PASSED.

Citation

Please cite the Zenodo record for the version of Genus2Rank used in your computations.
