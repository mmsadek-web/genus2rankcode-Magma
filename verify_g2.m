/* ======================================================================
   verify_g2.m  --  supplementary Magma file for
   "Non-isotrivial genus two families with infinitely many fibers of
    unchanged rank" by M. Sadek and M. A. Tawfik.

   Run with magma -b verify_g2.m. No input files or external packages.
   The last line of a successful run is ALL MAGMA CHECKS PASSED.
   Families 1, 2 and 3 denote
   F_0, F_1 and F_2. Family 4 is the -1 twist of F_0 used over Q(i).

   In the full matrix we store four exponents for each of -1,2,3,5,7
   and the fifteen primes q_ij in lexicographic order. The fifth exponent
   is the sum of the first four and the sixth is zero. Restrict replaces
   the four exponents of each q_ij by its single edge variable.
   A bit 0 represents sign +1 and a bit 1 represents sign -1.
   At odd primes LocalBits records valuation parity and the Legendre bit.
   At 2 it records valuation parity and the exponents of -1 and 5 in the unit.
   A place coded by 0 denotes the real place.

   RowMatrix imposes the local equations. ColumnMatrix independently
   maps each generator to the local quotients for either sign.
   CheckCharacters tests the reduced system for all 32 sign vectors and
   both Jacobi signs. ScanClasses and ScanRankTwo check the
   residue criteria for the primes below 6000 and print the counts;
   ScanRankTwo also compares an explicit list of primes. Family 4
   is included in the coordinate, pattern, trope and bisection checks.
   CheckFamily certifies exact Selmer dimensions for families 1-3, and
   CheckRankFour checks the data of the rank-four corollary for F_2.
   The proof of the general rank-jump theorem is geometric.
   ====================================================================== */
SetSeed(1);
Q := Rationals(); B := GF(2); Z := Integers();
Pairs := [ <i,j> : j in [i+1..6], i in [1..5] ];
assert Pairs[1] eq <1,2> and Pairs[15] eq <5,6>;
AA := [ [-9,-8,-3,-1,1,6], [-126,14,18,21,63,126],
        [-9,-7,-6,-2,-1,1], [-9,-8,-3,-1,1,6] ];
CC := [-1,-21,1,1]; RR := [179,53,73]; Places := [2,3,5,7,0];
FixedPrimes := [-1,2,3,5,7];
KP2 := [3,3,2];                       // k_2 <= v_2(M) = 3 (k_p = 1 = v_p(M) for odd p); the asserts in FixedImages with k_p imply condition (F)
MM  := [5030416718166840,110012448425880,110012448425880];
// FiveSigns: dim Sel(F; psi, epsilon) for the 32 sign vectors, indexed by
// 1 + 16*b(-1) + 8*b(2) + 4*b(3) + 2*b(5) + b(7); first epsilon = +1, then epsilon = -1.
FiveSigns := [ [ [19,11,9,7,11,7,7,7,13,9,7,7,7,9,7,9,10,6,8,6,6,8,6,6,6,4,8,6,6,8,8,8],
                 [19,9,13,5,9,9,5,9,13,7,9,5,7,13,5,13,11,7,9,7,7,11,13,11,11,9,11,7,9,9,13,9],
                 [19,12,13,6,12,11,8,9,15,8,9,6,8,13,8,13,12,7,8,7,7,12,13,12,12,9,12,7,9,12,13,8] ],
               [ [15,9,9,7,9,7,7,7,13,9,7,7,7,9,7,9,10,6,8,6,6,8,6,6,6,4,8,6,6,8,8,8],
                 [15,9,13,5,9,9,5,9,15,7,9,5,7,13,5,13,11,7,9,7,7,11,13,11,11,9,11,7,9,9,13,9],
                 [15,12,13,6,12,11,8,9,13,8,9,6,8,13,8,13,12,7,8,7,7,12,13,12,12,9,12,7,9,12,13,8] ] ];
// the sign vectors at which the two values differ: (+,+,+,+,+),(+,+,+,+,-),(+,+,-,+,+),(+,-,+,+,+)
assert {i : i in [1..32] | exists{fi : fi in [1..3] | FiveSigns[1][fi][i] ne FiveSigns[2][fi][i]}} eq {1,2,5,9};
assert &and[IsEven(FiveSigns[1][fi][i]-FiveSigns[2][fi][i]) : i in [1..32], fi in [1..3]];

// ---------------------------------------------------------------- basics
function LocalBits(z,p)
    z := Q!z; assert z ne 0;
    if p eq 0 then return [B | z lt 0 select 1 else 0]; end if;
    v := Valuation(z,p); u := z/p^v;
    if p eq 2 then
        u := (Z!Numerator(u)*InverseMod(Z!Denominator(u),8)) mod 8;
        return [B | v mod 2, u in {3,7} select 1 else 0,
                            u in {3,5} select 1 else 0];
    end if;
    u := GF(p)!Numerator(u)/(GF(p)!Denominator(u));
    return [B | v mod 2, IsSquare(u) select 0 else 1];
end function;
function LegendreBit(z,p)
    z := Q!z; assert Valuation(z,p) eq 0;
    return LocalBits(z,p)[2];
end function;
function WVector(e,c0,k)
    return [ i eq k select c0*&*[e[k]-e[j]: j in [1..6] | j ne k]
                      else e[k]-e[i] : i in [1..6] ];
end function;
function Normalize(v)
    return Vector(B,&cat[[v[i][j]+v[6][j]: j in [1..#v[1]]] : i in [1..4]]);
end function;
function Support(z)
    z := Q!z;
    return {t[1]:t in Factorization(Abs(Numerator(z)*Denominator(z)))};
end function;
function Mask(z,primes)
    z := Q!z;
    assert Support(z) subset Seqset(primes[2..#primes]);
    return Vector(B,[z lt 0 select 1 else 0] cat [Valuation(z,p) mod 2:p in primes[2..#primes]]);
end function;
function CharacterValue(z,chi,primes)
    return InnerProduct(Mask(z,primes),chi);
end function;
// Local class of r (equivalently of every q_ij) at p in Pi, read off from
// the character via quadratic reciprocity (admissibility and the fixed-place conditions).
function ClassOfR(p,chi,primes)
    if p eq 0 then return [B|0]; end if;
    if p eq 2 then return [B|0,chi[1],chi[2]]; end if;
    return [B|0,chi[Index(primes,p)]+(p mod 4 eq 3 select chi[1] else B!0)];
end function;

// Point counts on smooth models of y^2 = g over finite fields; Jacobian orders.
function CountHyp(g,K)      // points on the smooth model of y^2 = g over the finite field K
    total:=Degree(g) mod 2 eq 1 select 1 else (IsSquare(LeadingCoefficient(g)) select 2 else 0);
    for x in K do
        b:=Evaluate(g,x); total+:= b eq 0 select 1 else (IsSquare(b) select 2 else 0);
    end for;
    return total;
end function;
function JacOrder(fi,p)      // #J_infty(F_p) for the fiber at infinity y^2 = c prod(2a_i X - 1)
    counts:=[];
    for n in [1,2] do
        K:=GF(p^n); S<X>:=PolynomialRing(K);
        Append(~counts,CountHyp(CC[fi]*&*[2*z*X-1:z in AA[fi]],K));
    end for;
    a1:=p+1-counts[1]; a2:=(counts[2]-p^2-1+a1^2) div 2;
    return 1-a1+a2-p*a1+p^2, counts[1];
end function;
// ------------------------------------------------- fixed local images I_v
function Generators(fi,p)
    tors := [12,13,14,15]; pts := [Q | ];
    if p eq 0 then
        tors := fi in {1,2} select [13,15] else [12,14];
    elif p eq 2 then
        pts := [[Q|-5/2,1/6],[-1/6,-7/8],[-1,1]][fi];
    elif p eq 3 and fi eq 1 then tors := [12,13,15]; pts := [Q|-1];
    elif p eq 5 and fi eq 2 then tors := [13,14]; pts := [Q|-1,0];
    elif p eq 5 and fi eq 3 then tors := [12,13]; pts := [Q|-1,-3/2];
    end if;
    return tors,pts;
end function;
// Returns the annihilators of I_v (for the rows) and I_v itself (for columns).
function FixedImages(fi)
    a := AA[fi]; c0 := CC[fi]*&*[2*z:z in a]; e := [Q|1/(2*z):z in a];
    spaces := [* *]; images := [* *];
    for p in Places do
        tors,pts := Generators(fi,p); rows := [];
        for kl in tors do
            k := kl div 10; l := kl mod 10;
            wk := WVector(e,c0,k); wl := WVector(e,c0,l);
            v := [LocalBits(wk[i]*wl[i],p):i in [1..6]];
            assert &+[Vector(B,w):w in v] eq 0;
            Append(~rows,Normalize(v));
        end for;
        for x in pts do       // x lifts to a local point: f_infty(x) is a local square
            assert &or[b ne 0:b in LocalBits(c0*&*[x-z:z in e],p)] eq false;
            wk := WVector(e,c0,1);
            v := [LocalBits((x-e[i])*wk[i],p):i in [1..6]];
            assert &+[Vector(B,w):w in v] eq 0;
            Append(~rows,Normalize(v));
        end for;
        L := Matrix(rows);
        assert Rank(L) eq (p eq 0 select 2 else p eq 2 select 6 else 4);
        Append(~spaces,Basis(Nullspace(Transpose(L))));
        Append(~images,RowSpace(L));
        if p ne 0 then        // precisions in condition (F)
            tp := p eq 2 select 3 else 1;
            kp := p eq 2 select KP2[fi] else 1;
            assert &and[2*kp ge tp-Valuation(a[i]*a[j],p): i,j in [1..6] | i ne j];
            assert &and[2*kp ge tp+Valuation(2*z*x-1,p)-Valuation(z^2,p): z in a,x in pts];
        end if;
    end for;
    return spaces, images;
end function;

// --------------------------------------------------------- family data
function FamilyData(fi)
    a:=AA[fi]; c0:=CC[fi]*&*[2*z:z in a]; alphas:=[a[t[1]]*a[t[2]]:t in Pairs];
    assert #Seqset(alphas) eq 15;
    assert c0 eq [-82944,2667168^2,-48384][fi];
    assert Maximum([Abs(z):z in alphas]) eq [72,15876,63][fi];
    pi:=Support(2*CC[fi]*&*a*&*[a[t[1]]-a[t[2]]:t in Pairs]);
    assert pi eq {2,3,5,7};
    pp:=&join[Support(alphas[i]-alphas[j]):i,j in [1..15]|i lt j];
    extra:=Sort(Setseq(pp diff pi));
    assert extra eq (fi eq 1 select [11,13,17,19,23,31,47,53,73]
                                         else [11,13,17,19,23,43,47,61]);
    primes:=FixedPrimes cat extra;
    deltas:=[Q|c0*&*[(a[j]-a[t[1]])*(a[t[2]]-a[j])/(2*a[j]):j in [1..6]|j notin {t[1],t[2]}]:t in Pairs];
    assert IsSquare((&*deltas)/c0);                                    // product of the fifteen node units
    return primes,alphas,deltas;
end function;

// -------------------------------------------- assembly 1: rows (equations)
// Nullspace in Magma is a LEFT kernel; Selmer = Nullspace(Transpose(M)).
// eps is a bit: eps = 0 is epsilon = +1, and eps = 1 (epsilon = -1) multiplies every
// Legendre symbol (q_ij/q_ab) by -1 (full local unit equations).
function RowMatrix(fi,chi,primes,alphas,deltas,ann : eps:=0)
    rows:=[]; V:=VectorSpace(B,80); U:=VectorSpace(B,4);
    coord:=[U.i:i in [1..4]] cat [U![1,1,1,1],U!0];
    for placeidx in [1..5] do
        p:=Places[placeidx]; b:=p eq 0 select 1 else p eq 2 select 3 else 2;
        rb:=ClassOfR(p,chi,primes);
        scalars:=[LocalBits(z,p):z in FixedPrimes] cat [rb:j in [1..15]];
        for h in ann[placeidx] do
            row:=V!0;
            for gen in [1..20] do for i in [1..4] do
                row[4*(gen-1)+i]:=&+[scalars[gen][k]*h[b*(i-1)+k]:k in [1..b]];
            end for; end for;
            Append(~rows,row);
        end for;
    end for;
    for edge in [1..15] do
        u:=Pairs[edge][1]; v:=Pairs[edge][2];
        raw:=[B| i in {u,v} select 1 else 0:i in [1..6]];
        ev:=U![raw[i]+raw[6]:i in [1..4]];
        for h in Basis(Nullspace(Transpose(Matrix([ev])))) do
            row:=V!0;
            for i in [1..4] do row[4*(4+edge)+i]:=h[i]; end for;
            Append(~rows,row);
        end for;
        pf:=coord[u]+coord[v]; row:=V!0;
        for gen in [1..20] do
            if gen eq 5+edge then continue; end if;
            bit:=gen le 5 select chi[gen] else (CharacterValue(alphas[edge]-alphas[gen-5],chi,primes)+B!eps);
            for i in [1..4] do row[4*(gen-1)+i]:=bit*pf[i]; end for;
        end for;
        k:=Minimum([i:i in [1..4]|ev[i] ne 0]);
        row[4*(4+edge)+k]:=CharacterValue(deltas[edge],chi,primes);
        Append(~rows,row);
    end for;
    return Matrix(rows);
end function;
function RestrictionMatrix()
    V:=VectorSpace(B,80); rows:=[V.i:i in [1..20]];
    for edge in [1..15] do
        t:=Pairs[edge]; row:=V!0;
        raw:=[B|i in {t[1],t[2]} select 1 else 0:i in [1..6]];
        for i in [1..4] do row[4*(4+edge)+i]:=raw[i]+raw[6]; end for;
        Append(~rows,row);
    end for;
    return Matrix(rows);
end function;
Restrict:=RestrictionMatrix();

// ------------------------------------- assembly 2: quotient columns
// Local Kummer image at q_ab: X_ab plus the vector with coordinate a
// = q*nu^eta, coordinate b = q, coordinate k = nu^eta, k the least index
// outside {a,b}.
function NodeImage(u,v,kappa)
    W:=VectorSpace(B,8); gens:=[];
    for Sub in Subsets({1..6}) do
        if IsEven(#Sub) and ((u in Sub) eq (v in Sub)) then
            Append(~gens,W!Normalize([[B|0, i in Sub select 1 else 0]:i in [1..6]]));
        end if;
    end for;
    assert Dimension(sub<W|gens>) eq 3;                                // X_ab
    k:=Minimum([i:i in [1..6]|i notin {u,v}]);
    w:=[[B|0,0]:i in [1..6]]; w[u]:=[B|1,kappa]; w[v]:=[B|1,0]; w[k]:=[B|0,kappa];
    Append(~gens,W!Normalize(w));
    S:=sub<W|gens>; assert Dimension(S) eq 4;
    return S;
end function;
function ColumnMatrix(fi,chi,primes,alphas,deltas,imgs : eps:=0)
    maps:=[* *]; sc:=[* *];
    for idx in [1..5] do
        S:=imgs[idx]; _,phi:=quo<Generic(S)|S>; Append(~maps,phi);
        p:=Places[idx]; rb:=ClassOfR(p,chi,primes);
        Append(~sc,[LocalBits(z,p):z in FixedPrimes] cat [rb:j in [1..15]]);
    end for;
    for edge in [1..15] do
        u:=Pairs[edge][1]; v:=Pairs[edge][2];
        S:=NodeImage(u,v,CharacterValue(deltas[edge],chi,primes));
        _,phi:=quo<Generic(S)|S>; Append(~maps,phi);
        Append(~sc,[[B|0,chi[g]]:g in [1..5]] cat
                   [j eq edge select [B|1,0]
                     else [B|0,CharacterValue(alphas[edge]-alphas[j],chi,primes)+B!eps]:j in [1..15]]);
    end for;
    rows:=[];
    for gen in [1..20] do for i in [1..4] do
        entries:=[B|];
        for idx in [1..20] do
            s:=sc[idx][gen]; b:=#s;
            vv:=[[B|0:k in [1..b]]:l in [1..6]]; vv[i]:=s; vv[5]:=s;
            entries cat:=Eltseq(maps[idx](Domain(maps[idx])!Normalize(vv)));
        end for;
        Append(~rows,Vector(B,entries));
    end for; end for;
    C:=Matrix(rows); assert Nrows(C) eq 80 and Ncols(C) eq 80;
    return C;
end function;

// ------------------------------------------- generic classes (formal)
function FormalW(fi,k)
    a:=AA[fi]; c0:=CC[fi]*&*[2*z:z in a]; V:=VectorSpace(B,20); out:=[];
    for i in [1..6] do
        z:=V!0;
        if i eq k then
            coeff:=Q!c0;
            for j in [1..6] do
                if j eq k then continue; end if;
                coeff*:=(a[j]-a[k])/(2*a[k]*a[j]);
                z[5+Index(Pairs,<Minimum(k,j),Maximum(k,j)>)]+:=1;
            end for;
        else
            coeff:=(a[i]-a[k])/(2*a[k]*a[i]);
            z[5+Index(Pairs,<Minimum(k,i),Maximum(k,i)>)]:=1;
        end if;
        m:=Mask(coeff,FixedPrimes); for j in [1..5] do z[j]:=m[j]; end for;
        Append(~out,z);
    end for;
    return out;
end function;
function Encode(v)
    assert &+v eq 0;
    return Vector(B,[v[i][gen]+v[6][gen]:i in [1..4],gen in [1..20]]);
end function;
// Torsion, then Q_infty (F_1, F_0'), R_0 (F_2), tau (F_2, F_0').
function GenericImages(fi)
    w:=FormalW(fi,1);
    images:=[Encode([w[i]+wk[i]:i in [1..6]]) where wk is FormalW(fi,k):k in [2..6]];
    assert Rank(Matrix(images)) eq 4;
    if fi in {2,4} then Append(~images,Encode(w)); end if;
    if fi eq 3 then
        a:=AA[fi]; v:=w;
        for i in [1..6] do
            partner:=Index(a,-8-a[i]); m:=Mask(-1/(2*a[i]),FixedPrimes);
            for j in [1..5] do v[i][j]+:=m[j]; end for;
            v[i][5+Index(Pairs,<Minimum(i,partner),Maximum(i,partner)>)]+:=1;
        end for;
        Append(~images,Encode(v));
    end if;
    if fi in {3,4} then
        ratios:= fi eq 3 select [Q|1/81,3/343,1/144,1/16,3/7,1]
                               else [Q|160/567,21/80,16/105,32/15,48/7,1];
        v:=[VectorSpace(B,20)!0:i in [1..6]];
        for i in [1..6] do
            m:=Mask(ratios[i],FixedPrimes);
            for j in [1..5] do v[i][j]:=m[j]; end for;
            for j in [1..6] do
                if j ne i and ((i le 3) eq (j le 3)) then
                    v[i][5+Index(Pairs,<Minimum(i,j),Maximum(i,j)>)]+:=1;
                end if;
            end for;
        end for;
        Append(~images,Encode(v));
    end if;
    return Matrix(images);
end function;

// ============================================================ CHECKS
// Delete the dependent rows in their given order, recording their indices.
function IndependentRowIndices(A)
    chosen:=[];
    for i in [1..Nrows(A)] do
        ids:=chosen cat [i];
        if Rank(Matrix([A[k]:k in ids])) eq #ids then chosen:=ids; end if;
    end for;
    return chosen;
end function;

procedure CheckFamily(fi)
    // In these three families the exhibited classes span the selected Selmer group.
    assert fi in {1,2,3};
    primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi); r:=RR[fi];
    // modulus M and admissibility of r
    M:=8*&*[p:p in primes[3..#primes]];
    assert M eq MM[fi] and Valuation(M,2) eq 3 and KP2[fi] le 3;
    assert &and[Valuation(M,p) eq 1:p in [3,5,7]];
    assert IsPrime(r) and r gt 2 and M mod r ne 0;
    chi:=Vector(B,[LegendreBit(z,r):z in primes]);
    // reciprocity translation used by both assemblies agrees with r itself
    assert &and[ClassOfR(p,chi,primes) eq LocalBits(r,p):p in Places | p ne 0];
    assert &and[CharacterValue(alphas[i]-alphas[j],chi,primes) eq LegendreBit(alphas[i]-alphas[j],r)
                :i,j in [1..15]|i ne j];
    assert &and[CharacterValue(d,chi,primes) eq LegendreBit(d,r):d in deltas];
    // Compare both assemblies at the designated prime.
    Mr:=RowMatrix(fi,chi,primes,alphas,deltas,ann); N:=Mr*Transpose(Restrict);
    Cc:=ColumnMatrix(fi,chi,primes,alphas,deltas,imgs);
    Sel:=Nullspace(Transpose(Mr));
    assert Nullspace(Cc) eq Sel;                    // same subspace, not just dimension
    assert Rank(Mr) eq 45+Rank(N);
    assert Dimension(Sel) eq 3+fi;
    G:=GenericImages(fi); assert G*Transpose(Mr) eq 0 and G*Cc eq 0;
    assert Rank(G) eq 3+fi;
    assert RowSpace(G) eq Sel;
    basisRows:=[1,2,3,4] cat [i:i in [6..Nrows(G)]];
    assert RowSpace(Matrix([G[i]:i in basisRows])) eq Sel;          // basis in the selected fibers
    for eps in [0,1] do
        fullMatrix:=RowMatrix(fi,chi,primes,alphas,deltas,ann : eps:=eps);
        assert RowSpace(Matrix([G[i]:i in basisRows])) eq Nullspace(Transpose(fullMatrix));
        reduced:=fullMatrix*Transpose(Restrict);
        ids:=[1..20] cat [20+4*i:i in [1..15]];
        A:=Matrix([reduced[i]:i in ids]);
        rowIDs:=IndependentRowIndices(A); colIDs:=IndependentRowIndices(Transpose(A));
        minor:=Matrix(B,#rowIDs,#colIDs,[A[i,j]:j in colIDs,i in rowIDs]);
        assert #rowIDs eq 32-fi and Determinant(minor) eq 1;
        printf "Family %o, epsilon %o, deleted rows %o, columns %o.\n",
            fi,eps eq 0 select 1 else -1,[i:i in [1..35]|i notin rowIDs],
            [j:j in [1..35]|j notin colIDs];
    end for;
    assert Rank(Submatrix(G,1,21,Nrows(G),60)) eq Rank(G);       // valuation patterns
    F:=Submatrix(Mr,1,1,Nrows(Mr)-60,20);                        // fiber at infinity
    assert 20-Rank(F) eq 4;
    split:=[10*Pairs[j][1]+Pairs[j][2]:j in [1..15]|LegendreBit(deltas[j],r) eq 0];
    assert split eq [[12,15,25,34,36,46],[14,24,34,45,46],
                     [12,13,14,16,23,24,26,34,36,46]][fi];
    printf "Family %o (r=%o, M=%o): rank %o, reduced rank %o, Selmer dimension %o (row = column kernel), infinity dimension %o; generic images passed.\n",
           fi,r,M,Rank(Mr),Rank(N),Dimension(Sel),20-Rank(F);
end procedure;

// Local equations after imposing all fifteen valuation conditions.
procedure CheckCharacters(fi,eps)
    primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi);
    V:=VectorSpace(B,#primes);
    zero:=RowMatrix(fi,V!0,primes,alphas,deltas,ann : eps:=eps);
    // Each entry is affine-linear in the character. After restriction every
    // coefficient belonging to an auxiliary prime must vanish.
    for i in [6..#primes] do
        M:=RowMatrix(fi,V.i,primes,alphas,deltas,ann : eps:=eps);
        assert (M-zero)*Transpose(Restrict) eq 0;
    end for;
    for idx in [0..31] do
        chi:=V!0;
        for i in [1..5] do chi[i]:=(idx div 2^(5-i)) mod 2; end for;
        M:=RowMatrix(fi,chi,primes,alphas,deltas,ann : eps:=eps);
        reduced:=M*Transpose(Restrict);
        d:=35-Rank(reduced);
        assert d eq 80-Rank(M) and d eq FiveSigns[eps+1][fi][idx+1];
        C:=ColumnMatrix(fi,chi,primes,alphas,deltas,imgs : eps:=eps);
        assert Nullspace(C) eq Nullspace(Transpose(M));
        if fi eq 1 then attains:=idx eq 25;
        elif fi eq 2 then attains:=chi[1] eq 0 and chi[4] eq 1 and chi[3]+chi[5] eq 1;
        else attains:=chi[1] eq 0 and chi[3] eq 0 and chi[4] eq 1 and chi[5] eq 1;
        end if;
        assert d ge 3+fi and ((d eq 3+fi) eq attains);
        if idx eq 0 and fi eq 1 then assert d eq [19,15][eps+1]; end if;
    end for;
    printf "Family %o, epsilon %o: all 32 sign vectors and auxiliary-prime cancellations passed.\n",
           fi,eps eq 0 select 1 else -1;
end procedure;

// residue-prime criterion for F_0 (fi = 1) and F_1 (fi = 2): all primes
// 3 <= r < bound with r not dividing M.
procedure ScanClasses(fi,bound,target,modulus,residues,expectedScanned,expectedHits)
    primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi);
    V:=VectorSpace(B,#primes); excluded:=Seqset(primes[2..#primes]);
    M0:=RowMatrix(fi,V!0,primes,alphas,deltas,ann);
    ch:=[RowMatrix(fi,V.i,primes,alphas,deltas,ann)+M0:i in [1..#primes]];
    hits:=0; scanned:=0;
    for r in PrimesInInterval(3,bound-1) do
        if r in excluded then continue; end if;
        scanned+:=1;
        chi:=Vector(B,[LegendreBit(z,r):z in primes]); M:=M0;
        for j in [1..#primes] do if chi[j] eq 1 then M+:=ch[j]; end if; end for;
        d:=80-Rank(M); assert d ge target;
        assert (d eq target) eq (r mod modulus in residues);
        if d eq target then hits+:=1; end if;
    end for;
    assert scanned eq expectedScanned and hits eq expectedHits;
    printf "Family %o scan: %o primes r < %o, %o with Selmer dimension %o, all in the %o classes mod %o.\n",
           fi,scanned,bound,hits,target,#residues,modulus;
end procedure;

// residue-prime criterion for F_2: all primes 3 <= r < bound with r not dividing M.
procedure ScanRankTwo(bound,expectedScanned,expectedHits)
    fi:=3; primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi);
    V:=VectorSpace(B,#primes); excluded:=Seqset(primes[2..#primes]);
    M0:=RowMatrix(fi,V!0,primes,alphas,deltas,ann);
    ch:=[RowMatrix(fi,V.i,primes,alphas,deltas,ann)+M0:i in [1..#primes]];
    residues:=[13,73,97,157,313,397]; hits:=[]; scanned:=0;
    for r in PrimesInInterval(3,bound-1) do
        if r in excluded then continue; end if;
        scanned+:=1;
        chi:=Vector(B,[LegendreBit(z,r):z in primes]); M:=M0;
        for j in [1..#primes] do if chi[j] eq 1 then M+:=ch[j]; end if; end for;
        d:=80-Rank(M); assert d ge 6;
        assert (d eq 6) eq (r mod 420 in residues);
        if d eq 6 then
            Append(~hits,r);
            Cc:=ColumnMatrix(fi,chi,primes,alphas,deltas,imgs);
            assert 80-Rank(Cc) eq 6 and Nullspace(Cc) eq Nullspace(Transpose(M));
        end if;
    end for;
    assert scanned eq expectedScanned and hits eq expectedHits;
    printf "F_2 scan: %o primes r < %o, %o with Selmer dimension 6 (row and column assemblies), all in the six classes mod 420.\n",
           scanned,bound,#hits;
end procedure;

procedure CheckGeometry()
    R<x>:=PolynomialRing(Q);
    // Remark 5.7: an increasing affine change of the pair products preserves this ratio.
    for fi in [1..3] do
        a:=AA[fi];
        products:=Sort([a[t[1]]*a[t[2]]:t in Pairs]);
        assert #Seqset(products) eq 15;
        assert (products[2]-products[1])/(products[15]-products[1])
               eq [Q|1/21,1/3,1/36][fi];
    end for;
    // The change in the fifteen unit equations upon reversing the Jacobi sign
    // is the adjacency matrix on edges meeting in one vertex.
    edgeChange:=Matrix(B,15,15,[#({a[1],a[2]} meet {b[1],b[2]}) mod 2:
                         a,b in Pairs]);
    assert Rank(edgeChange) eq 4;
    // Valuation patterns of the torsion, infinity, symmetry and trope classes.
    E:=[<i,j>:j in [i+1..6],i in [1..5]]; W:=VectorSpace(B,15);
    ev:=func<S|W![#({e[1],e[2]} meet S) eq 1 select 1 else 0:e in E]>;
    cuts:=[ev({i,j}):i,j in [1..6]|i lt j];
    tr:=[W![({e[1],e[2]} subset I or {e[1],e[2]} meet I eq {}) select 1 else 0:e in E]:I in Subsets({1..6},3)];
    st:=ev({1}); sm:=st+W![e in {<1,6>,<2,5>,<3,4>} select 1 else 0:e in E];
    rk:=func<L|Dimension(sub<W|L>)>;     // patterns of Q_infty, R_0, tau_I
    assert rk(cuts cat [st,sm] cat tr) eq 7 and rk(cuts cat [sm] cat tr) eq 6;
    assert rk(cuts cat [st] cat tr) eq 6 and rk(cuts cat [st,sm]) eq 6;
    assert Rank(Submatrix(GenericImages(4),1,21,7,60)) eq 6;
    // Any two different matching-plus-star patterns, together with a trope.
    matchings:=[S:S in Subsets(Seqset(E),3) | #(&join[{e[1],e[2]}:e in S]) eq 6];
    assert #matchings eq 15;
    patterns:=[st+W![e in S select 1 else 0:e in E]:S in matchings];
    assert &and[rk(cuts cat [patterns[i],patterns[j],tr[1]]) eq 7:i,j in [1..15]|i lt j];
    assert &*[x-(z+4):z in AA[3]] eq (x^3-19*x)^2-900;
    assert Sort([Q|126/z-4:z in AA[2]]) eq [-5,-3,-2,2,3,5];
end procedure;

procedure CheckTropes()
    S<x,T>:=PolynomialRing(Q,2); R<u>:=PolynomialRing(Q);
    h:=[S!1,2*x,4*x^2-T]; sp:=[S!2,2*x,4*x^2-2*T,8*x^3-6*x*T];
    for fi in [3,4] do
        a:=AA[fi]; checked:=0;
        for j in [2..5], k in [j+1..6] do
            I:={1,j,k};
            gI:=&*[u-a[i]:i in I];
            hI:=&*[u-a[i]:i in [1..6]|i notin I];
            Ac:=Coefficients(gI); Bc:=Coefficients(hI);
            theta:=S!0; psi:=S!0;
            for l,m in [0..3] do
                psi+:=Ac[l+1]*Bc[m+1]/2*T^Minimum(l,m)*sp[Abs(l-m)+1];
                if l gt m then theta+:=(Ac[l+1]*Bc[m+1]-Ac[m+1]*Bc[l+1])*T^m*h[l-m]; end if;
            end for;
            assert &*[2*z*x-z^2-T:z in a] eq psi^2-(x^2-T)*theta^2;   // (7)
            alpha:=MonomialCoefficient(theta,x^2); assert alpha ne 0;
            lambdas:=[];
            for i in [1..6] do                                          // (8)
                thetaValue:=Evaluate(theta,[(a[i]^2+T)/(2*a[i]),T])/alpha;
                target:=&*[T-a[i]*a[b]:b in [1..6]|b ne i and ((b in I) eq (i in I))];
                bi:=i in I select Evaluate(hI,a[i]) else -Evaluate(gI,a[i]);
                lam:=bi/(a[i]^2*alpha);                 // Lemma 4.1(b)
                assert MonomialCoefficient(thetaValue,T^2) eq lam;
                assert thetaValue eq lam*target;
                Append(~lambdas,lam);
            end for;
            if I eq {1,2,3} then
                expected:=fi eq 3 select -20*(76*x^2+16*x*T+T^2+80*x-2*T-3)
                                        else -2*(420*x^2+124*x*T+13*T^2-1416*x-464*T-477);
                ratios:=fi eq 3 select [Q|1/81,3/343,1/144,1/16,3/7,1]
                                       else [Q|160/567,21/80,16/105,32/15,48/7,1];
                assert theta eq expected;
                assert [z/lambdas[6]:z in lambdas] eq ratios;
                gram:=Matrix(Q,3,3,[2*MonomialCoefficient(theta,x^2),MonomialCoefficient(theta,x*T),MonomialCoefficient(theta,x),
                    MonomialCoefficient(theta,x*T),2*MonomialCoefficient(theta,T^2),MonomialCoefficient(theta,T),
                    MonomialCoefficient(theta,x),MonomialCoefficient(theta,T),2*MonomialCoefficient(theta,S!1)]);
                assert Determinant(gram) ne 0;
            end if;
            checked+:=1;
        end for;
        assert checked eq 10;
        printf "Family %o: ten trope identities, all 60 evaluation formulas, displayed conic and ratios passed.\n",fi;
    end for;
end procedure;


// Coordinate changes, the equation of Theorem A, the symmetry section and inversion.
procedure CheckIdentities()
    F<T,x,m,d,lam>:=FunctionField(Q,5);
    for fi in [1..4] do
        a:=AA[fi]; c:=CC[fi]; c0:=c*&*[2*z:z in a];
        e:=[(z^2+T)/(2*z):z in a];
        assert c*&*[2*z*x-z^2-T:z in a] eq c0*&*[x-ei:ei in e];
        assert &and[e[i]-e[j] eq (a[j]-a[i])*(T-a[i]*a[j])/(2*a[i]*a[j]):i,j in [1..6]|i ne j];
        // Coordinate changes: models (A) and (B) of the fiber at t = m/d
        assert d^6*&*[2*z*x/d-z^2-m/d:z in a] eq &*[2*z*x-z^2*d-m:z in a];
        assert (d/m)^6*&*[2*z*(m*x/d)-z^2-m/d:z in a]
               eq &*[2*z*x-1-z^2*(d/m):z in a];
        E:=[(m+z^2*d)/(2*z):z in a];
        assert &and[E[i]-E[j] eq (a[j]-a[i])*(m-a[i]*a[j]*d)/(2*a[i]*a[j]):i,j in [1..6]|i ne j];
        // Lemma 3.3(b), including the twist by c.
        assert c*x^6*&*[2*z/(2*x)-1:z in a] eq c*&*[x-z:z in a];
        // Inversion with symbolic lambda: C^{a,c}_T ~ C^{lambda/a,c}_{lambda^2/T}
        assert &*[2*(lam/z)*(lam*x/T)-(lam/z)^2-lam^2/T:z in a]
               eq lam^12/(&*[z^2:z in a]*T^6)*&*[2*z*x-T-z^2:z in a];
    end for;
    a:=AA[3];                                       // symmetry point P_{x_0} at x_0 = -4
    E:=[(m+z^2*d)/(2*z):z in a];
    assert &and[-4*d-E[i] eq -(m-a[i]*(-8-a[i])*d)/(2*a[i]):i in [1..6]];
    assert &*[2*z*x-z^2-T:z in a] eq                // Theorem A, the displayed equation
           (1+T-2*x)*(2*x+1+T)*(4*x+4+T)*(12*x+36+T)*(14*x+49+T)*(18*x+81+T);
    print "Coordinate changes, difference formulas, the equation of Theorem A, P_{x_0} coordinates and inversion identity passed.";
end procedure;

// Explicit bisections, the two elliptic quotients, and local data at 23.
procedure CheckJumps()
    R<T>:=PolynomialRing(Q); F<u>:=FunctionField(Q);
    // <family, nodes {i,j}, {k,l}, x_L, kappa, D_L, tau, w, branch points (finite)>
    data:=[<1,[1,2],[3,6],-(1/18)*(2*T+9),7/81,-7*T*(11*T+18),
             -126/(u^2+77),-126*u/(u^2+77),[Q|0,-18/11]>,
           <2,[1,4],[2,6],(1/36)*(T+756),24,14*(2646-5*T),
             (37044-u^2)/70,u,[Q|2646/5]>,
           <3,[1,4],[2,5],-(1/22)*(3*T+67),80/1331,-2*(7*T+6)*(7*T+39),
             -(6*u^2+78)/(7*u^2+14),u*(7*(-(6*u^2+78)/(7*u^2+14))+6),[Q|-6/7,-39/7]>,
           <4,[1,5],[2,6],-(1/13)*(T+61),75/2197,(7*T-249)*(11*T-109),
             (249*u^2-109)/(7*u^2-11),u*(249-7*(249*u^2-109)/(7*u^2-11)),[Q|249/7,109/11]>];
    for dat in data do
        fi,ij,kl,xL,kappa,D,tau,w,br:=Explode(dat); a:=AA[fi]; c:=CC[fi];
        alphas:=[a[t[1]]*a[t[2]]:t in Pairs];
        f:=c*&*[2*z*xL-z^2-T:z in a];
        P1:=a[ij[1]]*a[ij[2]]; P2:=a[kl[1]]*a[kl[2]];
        assert f eq kappa^2*(T-P1)^2*(T-P2)^2*D;                       // factorization along the line
        onL:=[t:t in Pairs|Evaluate(xL,a[t[1]]*a[t[2]]) eq (a[t[1]]+a[t[2]])/2];
        assert #onL eq 2;                                                // no third node
        assert Degree(D) eq #br and Seqset([rt[1]:rt in Roots(D)]) eq Seqset(br);   // simple finite branch points (and infinity if deg 1)
        assert &and[b notin alphas:b in br];                            // salient branch point
        assert Evaluate(D,tau) eq w^2;                                   // parametrization
    end for;

    assert Seqset([Q|-126/z:z in AA[3]]) eq Seqset([Q|z:z in AA[2]]) and CC[2] eq -21;
    S<x>:=PolynomialRing(GF(13));
    assert CountHyp((x-4)*(x-9)*(x-25),GF(13)) eq 13+1-(-6);           // a_13(E1) = -6
    assert CountHyp(x*(x-4)*(x-9)*(x-25),GF(13)) eq 13+1-2;             // a_13(E2) = 2
    E1:=EllipticCurve([0,-38,0,361,-900]);
    assert jInvariant(E1) eq 361^3/11025 and Denominator(jInvariant(E1)) ne 1;
    assert CC[2]*&*[2*z*((4-T)/252)-1:z in AA[2]] eq ((T^3-19*T)^2-900)/36;
    // Reduction orders for the rank-zero pencil.
    assert [JacOrder(1,p):p in [11,13,17]] eq [80,176,368];

    // Corollary 1.1(b): residue classes at 23 and Chabauty data for F_1
    Qs<sv>:=PolynomialRing(Q); PZ<Zv>:=PolynomialRing(Qs);
    rr:=[4-126/t-126*t*sv : t in AA[2]];
    assert [Evaluate(u,0):u in rr] eq [Q|5,-5,-3,-2,2,3];
    Fs:=&*[Zv-u:u in rr];
    assert CC[2]*&*[(Q!1/126)*t*(4-Zv)-1-t^2*sv : t in AA[2]] eq (Q!1/36)*Fs;
    half:=Q!1/2;
    h2:=half*Coefficient(Fs,5); h1:=half*(Coefficient(Fs,4)-h2^2);
    h0:=half*(Coefficient(Fs,3)-2*h2*h1);
    Hs:=Zv^3+h2*Zv^2+h1*Zv+h0; Rm:=Fs-Hs^2; assert Degree(Rm) le 2;
    As:=Coefficient(Rm,2); Bs:=Coefficient(Rm,1); Cs:=Coefficient(Rm,0);
    assert [Evaluate(Coefficient(Hs,i),0):i in [0..3]] eq [Q|0,-19,0,1];
    assert Evaluate(Cs,0) eq -900 and Evaluate(As,0) eq 0 and Evaluate(Bs,0) eq 0;
    assert Coefficient(As,1) eq -1096200 and Coefficient(Bs,1) eq -4384800;
    assert (-1096200) mod 23 eq 3 and (-4384800) mod 23 eq 12 and (3*(-4)+12) mod 23 eq 0;
    K23:=GF(23); ri:=[Z!Evaluate(u,0):u in rr]; r0:=[K23!u:u in ri];
    F23:=func<z|&*[z-u:u in r0]>;
    assert {Z!z : z in K23 | F23(z) ne 0 and IsSquare(F23(z))} eq {4,7,16,19};
    assert &and[not IsSquare(K23!(u^2-9)) : u in [4,7,16,19]];
    assert K23!4 notin r0;
    for k in [1..6] do
        v:=[i eq k select &*[ri[k]-ri[j]:j in [1..6]|j ne k] else ri[k]-ri[i] : i in [1..6]];
        assert K23!(v[3]*v[6]) in {K23|16,18};
        assert K23!(v[3]*v[6]) ne 0 and IsSquare(K23!(v[3]*v[6]));
    end for;
    // Both Jacobi signs: nullity unchanged when every (q_ij/q_ab) is multiplied by -1
    for fi in [1..3] do
        primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi);
        chi:=Vector(B,[LegendreBit(z,RR[fi]):z in primes]);
        M0:=RowMatrix(fi,chi,primes,alphas,deltas,ann);
        M1:=RowMatrix(fi,chi,primes,alphas,deltas,ann : eps:=1);
        assert 80-Rank(M0) eq 3+fi and Rank(M1) eq Rank(M0);
    end for;
    print "Bisections, F1-F2 twist, E1/E2 at 13, #J_infty(F_p), Chabauty data at 23, epsilon check passed.";
end procedure;


// Example configurations for the choice of the projection node. The proof in the paper treats all tuples.
// Points (x:T:z) and lines Ax+BT+Cz=0 are vectors over Q; cross products give
// the line through two points and the intersection point of two lines.
function Cross3(u,v)
    return Vector(Q,[u[2]*v[3]-u[3]*v[2],u[3]*v[1]-u[1]*v[3],u[1]*v[2]-u[2]*v[1]]);
end function;
function SameClass(u,v) return IsZero(Cross3(u,v)); end function;
procedure CheckNonThin()
    data:=[ <1,[138,13,237],[-56,-153,41],[126,19,243]>,
            <2,[4284,-151,-26460],[3031,72324,78],[249228,-7243,-2968812]>,
            <3,[51,4,156],[-152,261,43],[4122,341,12501]> ];
    for dat in data do
        fi,L0,R0,QR0:=Explode(dat); a:=AA[fi];
        node:=[Vector(Q,[(a[t[1]]+a[t[2]])/2,a[t[1]]*a[t[2]],1]):t in Pairs];
        ell:=[Vector(Q,[2*z,-1,-z^2]):z in a];          // l_m: 2a_m x - T - a_m^2 z = 0
        Qn:=node[Index(Pairs,<1,3>)]; p0:=Vector(Q,[1,0,0]);
        Lp:=Cross3(node[Index(Pairs,<1,2>)],node[Index(Pairs,<3,4>)]);
        R:=Cross3(Lp,ell[5]); Rp:=Cross3(Lp,ell[6]); QR:=Cross3(Qn,R);
        assert SameClass(Lp,Vector(Q,L0)) and SameClass(R,Vector(Q,R0))
               and SameClass(QR,Vector(Q,QR0));
        assert [t:t in [1..15]|InnerProduct(node[t],Lp) eq 0]
               eq [Index(Pairs,<1,2>),Index(Pairs,<3,4>)];
        assert InnerProduct(Qn,Lp) ne 0 and InnerProduct(p0,Lp) ne 0;
        assert not SameClass(R,Rp);
        assert not exists{P:P in node|SameClass(R,P) or SameClass(Rp,P)};
        assert [t:t in [1..15]|InnerProduct(node[t],QR) eq 0] eq [Index(Pairs,<1,3>)];
        assert not exists{l:l in ell|SameClass(QR,l)};
    end for;
    print "Sample configurations: the lines and residual intersections passed.";
end procedure;


// Corollary 8.4: two bisections of F_2 and the genus one curve Z.
procedure CheckRankFour()
    R<T>:=PolynomialRing(Q); a:=AA[3]; c:=CC[3];
    alphas:=[a[t[1]]*a[t[2]]:t in Pairs];
    data:=[<(T-11)/6,(40/9)*(T+7)*(T-2),(T+12)*(3*T+14),[<2,6>,<4,5>]>,
           <(T-59)/10,(168/125)*(T-9)*(T-14),(T+16)*(11*T-174),[<1,5>,<2,4>]>];
    for dat in data do
        xL,g,D,nodes:=Explode(dat);
        assert c*&*[2*z*xL-z^2-T:z in a] eq g^2*D;                   // factorization along the line
        assert [t:t in Pairs|Evaluate(xL,a[t[1]]*a[t[2]]) eq (a[t[1]]+a[t[2]])/2] eq nodes;
        rts:=Roots(D); assert #rts eq 2 and &and[rt[2] eq 1 and rt[1] notin alphas:rt in rts];
    end for;
    D1:=data[1][3]; D2:=data[2][3];
    assert IsEmpty(Seqset([r[1]:r in Roots(D1)]) meet Seqset([r[1]:r in Roots(D2)]));
    assert Evaluate(D1,-61) eq 91^2 and Evaluate(D2,-61) eq 195^2;    // the point on Z
    F<x>:=FunctionField(Q);
    assert Evaluate(D1*D2,1/x-12)*x^4 eq (3-22*x)*(1+4*x)*(11-306*x);   // the quotient curve E
    S<X>:=PolynomialRing(Q);
    assert 26928^2*Evaluate((3-22*X)*(1+4*X)*(11-306*X),X/26928) eq (X-3672)*(X+6732)*(X-968);
    E:=EllipticCurve((X-3672)*(X+6732)*(X-968));
    x0:=Q!(-1/49); y0:=Q!(91*195)*x0^2; assert y0 eq 2535/343;
    P:=E![26928*x0,26928*y0];
    assert #TwoTorsionSubgroup(E) eq 4 and Valuation(Discriminant(E),29) eq 0;
    E29:=ChangeRing(E,GF(29)); P29:=E29![GF(29)!P[1],GF(29)!P[2]];
    assert Order(P29) eq 5 and Order(P) eq 0;
    // Integral quotient used for the height bound in Corollary 8.4.
    quotient:=X*(X-1925)*(X-2601);
    tOnE:=6732/(x-1683)-12;
    assert 3366^2*Evaluate(D1*D2,tOnE)/(tOnE+12)^4 eq Evaluate(quotient,x);
    assert Evaluate(quotient,(X+6732)/4) eq (X-3672)*(X+6732)*(X-968)/64;
    assert Denominator(P[1]) mod 7 eq 0;
    points:=[<0,0>,<1275,33150>,<105,21840>,<495,38610>];
    classes:=[77,51,105,55];
    for i in [1..#points] do
        xx,yy:=Explode(points[i]);
        assert yy^2 eq Evaluate(quotient,xx);
        value:=xx eq 0 select 1925*2601 else xx;
        assert IsSquare((Q!value)/classes[i]);
    end for;
    primes:=[17,3,7,11];
    parity:=Matrix(B,4,4,[B!(Valuation(n,p) mod 2):p in primes,n in classes]);
    assert Rank(parity) eq 4;
    Eprime:=EllipticCurve(quotient);
    assert 2*(Eprime![1275,33150]) eq Eprime![2601,0];
    // Corollary 8.4, absolute simplicity: at T = -61 the primes 23, 103, 73, 67 divide
    // exactly one difference -61 - a_i a_j each, namely for {1,3},{2,3},{3,4},{3,5}, to the first power.
    for dat in [<23,<1,3>>,<103,<2,3>>,<73,<3,4>>,<67,<3,5>>] do
        p,pr:=Explode(dat);
        assert p notin {2,3,5,7};
        assert [t:t in Pairs|Valuation(-61-a[t[1]]*a[t[2]],p) gt 0] eq [pr];
        assert Valuation(-61-a[pr[1]]*a[pr[2]],p) eq 1;
    end for;
    X0:=Q!(26928*x0+6732)/4; assert 6732/(X0-1683)-12 eq -61;     // T(O) = -61 on E'
    print "Rank-four data for F_2: both bisections, the elliptic quotient, reduction at 29, four independent square classes and the four collision primes at T = -61 passed.";
end procedure;

// Reduction orders used in the proof of the torsion statement.
procedure CheckTorsion()
    assert GCD(80,368) eq 16 and 80 mod 17 ne 0 and 368 mod 11 ne 0;
    assert GCD(144,384) eq 48 and 144 mod 17 ne 0 and 384 mod 11 ne 0;
    for fi in [2,3] do
        assert [JacOrder(fi,p) : p in [11,13,17]] eq [144,240,384];
    end for;
    p:=29;
    for dat in [<2,2,1120>,<3,10,640>] do
        fi,t0,expected:=Explode(dat); a:=AA[fi];
        assert &and[(t0-a[i]*a[j]) mod p ne 0 : i,j in [1..6] | i lt j];
        counts:=[];
        for n in [1,2] do
            K:=GF(p^n); S<X>:=PolynomialRing(K);
            Append(~counts,CountHyp(CC[fi]*&*[2*z*X-z^2-t0 : z in a],K));
        end for;
        a1:=p+1-counts[1]; a2:=(counts[2]-p^2-1+a1^2) div 2;
        ord:=1-a1+a2-p*a1+p^2;
        assert GCD(144,ord) eq 16 and 144 mod 29 ne 0 and ord mod 11 ne 0;
        assert ord eq expected and ord mod 3 ne 0;
    end for;
    print "Torsion: #J_infty(F_p) = 144, 240, 384 for F_1 and F_2; #J_{t0}(F_29) = 1120, 640.";
end procedure;

// Finite search among symmetric tuples with |a_i| <= 45, distinct products a_i a_j and square
// product b. With s the common sum of the pairs and z = 2U - s, the fiber at infinity is
// y^2 = prod_j (z^2 - rho_j^2), and oo+ is (z,y) = (-s, 8 sqrt b). Its images on the
// quotients E1: Y^2 = f(X), (X,Y) = (z^2,y), and E2: Y^2 = g(X), (X,Y) = (D0/z^2, D0 y/z^3),
// are checked; both have full rational 2-torsion, so their rational torsion is killed by 24
// (Mazur). With full rational 2-torsion the possible exponents are 2, 4, 6, 8.
// Thus 24*P <> 0 proves that P, and also the image 2*P of [oo+ - oo-], has infinite order.
procedure CheckSearch45()
    R<X>:=PolynomialRing(Rationals()); count:=0; viaFirst:=0;
    for s in [-90..90] do
        prs:=[<u,s-u> : u in [-45..45] | u lt s-u and u ne 0 and s-u ne 0 and Abs(s-u) le 45];
        for c in Subsets({1..#prs},3) do
            a:=Sort(&cat[[prs[i][1],prs[i][2]] : i in c]);
            if #Seqset(a) lt 6 then continue; end if;
            b:=&*a;
            if b le 0 or not IsSquare(b) then continue; end if;
            if #{a[i]*a[j] : i,j in [1..6] | i lt j} lt 15 then continue; end if;
            count+:=1; assert s ne 0;
            D:=Setseq({Abs(2*z-s) : z in a}); assert #D eq 3 and 0 notin D;
            rb:=Isqrt(b); assert rb^2 eq b;
            f:=&*[X-d^2 : d in D];
            co:=Coefficients(f); D0:=co[1]; C0:=co[2]; B0:=co[3];     // f = X^3+B0*X^2+C0*X+D0
            g:=X^3+C0*X^2+B0*D0*X+D0^2;
            assert &and[Evaluate(g,D0/d^2) eq 0 : d in D];             // full 2-torsion on E2
            assert &*[(s^2-d^2) : d in D] eq 64*b;                     // oo+ = (-s, 8 sqrt b)
            E1:=EllipticCurve(f); P1:=E1![s^2,8*rb];
            if 24*P1 ne E1!0 then viaFirst+:=1; continue; end if;
            E2:=EllipticCurve(g); P2:=E2![D0/s^2,-8*D0*rb/s^3];
            assert 24*P2 ne E2!0;
        end for;
    end for;
    assert count eq 1550 and viaFirst eq 1546;
    printf "Bounded search and infinity obstruction: %o symmetric tuples, all with [oo+ - oo-] of infinite order (%o via the first quotient).\n",count,viaFirst;
end procedure;

// Remark 6.7. A reproducible sample of anharmonic orbits.
// For m = 3,...,10 take the six transforms of m, then apply x -> h(x+10).
// With c=1, Lemma 3.3 identifies the infinity fiber with Y^2=prod(U-a_i).
// The even model in Z=U-21h/2 maps to the cubic by X=Z^2. A point
// surviving multiplication by 24 proves positive rank, hence Sel_2 dim >=5.
procedure CheckOrbits()
    R<X>:=PolynomialRing(Q);
    for m in [3..10] do
        h:=m*(m-1);
        orbit:=[Q|m,1-m,1/m,m/(m-1),1/(1-m),(m-1)/m];
        a:=[Z!(h*(b+10)):b in orbit];
        assert #{a[i]*a[j]:i,j in [1..6]|i lt j} eq 15;
        rad:={(z-21*h/2)^2:z in a};
        assert #rad eq 3;
        f:=&*[X-r:r in rad];
        assert Evaluate(f,(X-21*h/2)^2) eq &*[X-z:z in a];
        E:=EllipticCurve(f);
        P:=E![(h/2)^2,h^3];
        assert 24*P ne E!0;
    end for;
    print "Eight explicit anharmonic orbits: positive rank at infinity.";
end procedure;

// Additional certificate for the stronger rank-four count.
// The two lines give disjoint branch loci. Their fiber product has
// a degree-two map to a curve of rank >= 5, giving exponent 5/2.
procedure CheckStrongerJump()
    R<T>:=PolynomialRing(Q); a:=AA[3];
    D1:=-(3*T-22)*(3*T-14); D2:=2*(29*T-427)*(47*T-618);
    L1:=-(T+26)/8; L2:=-11*(T+1)/38;
    assert &*[2*z*L1-z^2-T:z in a] eq ((5/32)*(T-18)*(T+6))^2*D1;
    assert &*[2*z*L2-z^2-T:z in a] eq ((240/6859)*(T-18)*(T+1))^2*D2;
    roots:={rt[1]:rt in Roots(D1*D2)};
    assert #roots eq 4 and IsEmpty(roots meet {Q|a[e[1]]*a[e[2]]:e in Pairs});
    t0:=Q!94/13;
    assert Evaluate(D1,t0) eq (20/13)^2 and Evaluate(D2,t0) eq (4520/13)^2;
    F<t>:=FunctionField(Q);
    xx:=120884-2109040/(3*t-22);
    g:=T*(T-25764)*(T-384514);
    assert (3163560/(3*t-22)^2)^2*Evaluate(D1*D2,t) eq Evaluate(g,xx);
    xs:=[Q|384514,25764,2229924,33436/9,3811704,6975264,390944];
    ys:=[Q|0,0,3011709120,150796360/27,7032593880,17874114000,30298160];
    assert &and[ys[i]^2 eq Evaluate(g,xs[i]):i in [1..7]];
    // Kummer homomorphism for (384514,0). Record sign and six valuations.
    vals:=[x eq 384514 select 384514*(384514-25764) else x-384514:x in xs];
    mat:=Matrix(B,7,7,[p eq -1 select (z lt 0 select 1 else 0)
                      else Valuation(z,p) mod 2 : z in vals,p in [-1,2,5,7,13,23,41]]);
    assert Determinant(mat) eq 1;
    // Move W_4 to infinity. The common index of the four collisions is 6.
    for dat in [<211,1>,<37,2>,<43,3>,<107,5>] do
        p,i:=Explode(dat);
        assert IsPrime(p) and 13 mod p ne 0 and p gt 7;
        assert [e:e in Pairs|Valuation(t0-a[e[1]]*a[e[2]],p) gt 0] eq [<i,6>];
        assert Valuation(t0-a[i]*a[6],p) eq 1;
    end for;
    print "Additional rank-four count: seven independent classes, four collision primes, exponent 5/2.";
end procedure;

// ============================================================ EXECUTION
// The blocks are independent and may be run in separate calculator jobs.
procedure RunChecks()
print "Magma version:", GetVersion();
for fi in [1..3] do CheckFamily(fi); end for;
CheckIdentities(); CheckGeometry(); CheckTropes(); CheckJumps(); CheckNonThin();
for fi in [1..3] do for eps in [0,1] do CheckCharacters(fi,eps); end for; end for;
// residue-prime criterion: residue classes and densities 6/192, 12/96, 6/96.
res0:=[r:r in [1..839]|r mod 24 eq 11 and r mod 5 in {1,4} and r mod 7 in {1,2,4}];
assert res0 eq [11,179,491,611,659,779] and EulerPhi(840) eq 192;
res1:=[r:r in [1..419]|r mod 4 eq 1 and r mod 5 in {2,3} and
        ((r mod 3 eq 1 and r mod 7 in {3,5,6}) or (r mod 3 eq 2 and r mod 7 in {1,2,4}))];
assert res1 eq [13,53,73,97,113,137,157,197,233,313,317,397];
residues:=[r:r in [1..419]|r mod 12 eq 1 and r mod 5 in {2,3} and r mod 7 in {3,5,6}];
assert residues eq [13,73,97,157,313,397] and EulerPhi(420) eq 96;
ScanClasses(1,6000,4,840,res0,770,23);
ScanClasses(2,6000,5,420,res1,771,99);
ScanRankTwo(6000,771,[73,97,157,313,397,433,577,733,853,937,997,1153,1237,1657,1693,
  1753,1777,1993,2113,2593,2617,2677,2833,2917,2953,3037,3253,3373,3433,3457,3517,
  3673,3793,3853,3877,4093,4177,4273,4297,4357,4513,4597,4933,5113,5197,5437,5557,
  5857,5953]);
CheckTorsion(); CheckRankFour(); CheckSearch45(); CheckOrbits(); CheckStrongerJump();
print "ALL MAGMA CHECKS PASSED.";
end procedure;
RunChecks();
