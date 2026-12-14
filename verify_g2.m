/* ======================================================================
   verify_g2.m  --  supplementary Magma file for
   "Non-isotrivial genus two families with infinitely many fibers of
    unchanged rank" by M. Sadek and M. A. Tawfik.

   Run with magma -b verify_g2.m. No input files or external packages.
   The last line of a successful run is ALL MAGMA CHECKS PASSED.
   Indices 1, 2 and 3 correspond to F_0, F_1 and F_2 in the paper.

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
   both Jacobi signs (Remark 7.2). CheckFamily certifies the minors
   and the bases in Proposition 7.1.
   ====================================================================== */
SetSeed(1);
Q := Rationals(); B := GF(2); Z := Integers();
Pairs := [ <i,j> : j in [i+1..6], i in [1..5] ];
assert Pairs[1] eq <1,2> and Pairs[15] eq <5,6>;
AA := [ [-9,-8,-3,-1,1,6], [-126,14,18,21,63,126],
        [-9,-7,-6,-2,-1,1] ];
CC := [-1,-21,1]; RR := [179,53,73]; Places := [2,3,5,7,0];
FixedPrimes := [-1,2,3,5,7];
KP2 := [3,3,2];                       // k_2 <= v_2(M) = 3 (k_p = 1 = v_p(M) for odd p); the asserts in FixedImages with k_p imply condition (F)
MM  := [5030416718166840,110012448425880,110012448425880];
TropeRatios := [Q|1/81,3/343,1/144,1/16,3/7,1];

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
// Proposition 7.1. Torsion, then Q_infty for F_1 or R_0 and tau for F_2.
function GenericImages(fi)
    w:=FormalW(fi,1);
    images:=[Encode([w[i]+wk[i]:i in [1..6]]) where wk is FormalW(fi,k):k in [2..6]];
    assert Rank(Matrix(images)) eq 4;
    if fi eq 2 then Append(~images,Encode(w)); end if;
    if fi eq 3 then
        a:=AA[fi]; v:=w;
        for i in [1..6] do
            partner:=Index(a,-8-a[i]); m:=Mask(-1/(2*a[i]),FixedPrimes);
            for j in [1..5] do v[i][j]+:=m[j]; end for;
            v[i][5+Index(Pairs,<Minimum(i,partner),Maximum(i,partner)>)]+:=1;
        end for;
        Append(~images,Encode(v));
        v:=[VectorSpace(B,20)!0:i in [1..6]];
        for i in [1..6] do
            m:=Mask(TropeRatios[i],FixedPrimes);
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

// Proposition 7.1. Indices in the reduced matrix start at 1.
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
        printf "F_%o, epsilon %o, minor of order %o with determinant 1.\n",
            fi-1,eps eq 0 select 1 else -1,#rowIDs;
        printf "  Deleted rows %o and columns %o.\n",
            [i:i in [1..35]|i notin rowIDs],[j:j in [1..35]|j notin colIDs];
    end for;
    assert Rank(Submatrix(G,1,21,Nrows(G),60)) eq Rank(G);       // valuation patterns
    F:=Submatrix(Mr,1,1,Nrows(Mr)-60,20);                        // fiber at infinity
    assert 20-Rank(F) eq 4;
    printf "F_%o (r=%o, M=%o). Ranks %o and %o. Selmer dimension %o, at infinity %o.\n",
           fi-1,r,M,Rank(Mr),Rank(N),Dimension(Sel),20-Rank(F);
end procedure;

// Remark 7.2. Bits of idx in decreasing order correspond to -1,2,3,5,7.
function Minimizers(fi,eps)
    primes,alphas,deltas:=FamilyData(fi); ann,imgs:=FixedImages(fi);
    V:=VectorSpace(B,#primes);
    zero:=RowMatrix(fi,V!0,primes,alphas,deltas,ann : eps:=eps);
    // Each entry is affine-linear in the character. After restriction every
    // coefficient belonging to an auxiliary prime must vanish.
    for i in [6..#primes] do
        M:=RowMatrix(fi,V.i,primes,alphas,deltas,ann : eps:=eps);
        assert (M-zero)*Transpose(Restrict) eq 0;
    end for;
    dims:=[];
    for idx in [0..31] do
        chi:=V!0;
        for i in [1..5] do chi[i]:=(idx div 2^(5-i)) mod 2; end for;
        M:=RowMatrix(fi,chi,primes,alphas,deltas,ann : eps:=eps);
        reduced:=M*Transpose(Restrict);
        d:=35-Rank(reduced);
        assert d eq 80-Rank(M);
        Append(~dims,d);
        C:=ColumnMatrix(fi,chi,primes,alphas,deltas,imgs : eps:=eps);
        assert Nullspace(C) eq Nullspace(Transpose(M));
        if idx eq 0 and fi eq 1 then assert d eq [19,15][eps+1]; end if;
    end for;
    assert Minimum(dims) eq 3+fi;
    return {i-1:i in [1..32]|dims[i] eq Minimum(dims)};
end function;

procedure CheckCharacters(fi)
    plus:=Minimizers(fi,0); minus:=Minimizers(fi,1);
    assert plus eq minus and #plus eq [1,4,2][fi];
    printf "F_%o, both signs. Minimum %o, density %o (%o of 32 characters).\n",
           fi-1,3+fi,#plus/32,#plus;
    if fi eq 1 then print "F_0, trivial character. Dimensions 19 and 15."; end if;
end procedure;

procedure CheckGeometry()
    // Remark 5.7. an increasing affine change of the pair products preserves this ratio.
    for fi in [1..3] do
        a:=AA[fi];
        products:=Sort([a[t[1]]*a[t[2]]:t in Pairs]);
        assert #Seqset(products) eq 15;
        assert (products[2]-products[1])/(products[15]-products[1])
               eq [Q|1/21,1/3,1/36][fi];
    end for;
    // Proposition 6.3. The change in the fifteen unit equations upon reversing the Jacobi sign
    // is the adjacency matrix on edges meeting in one vertex.
    edgeChange:=Matrix(B,15,15,[#({a[1],a[2]} meet {b[1],b[2]}) mod 2:
                         a,b in Pairs]);
    assert Rank(edgeChange) eq 4;
    // Valuation patterns of the torsion, infinity, symmetry and trope classes.
    E:=[<i,j>:j in [i+1..6],i in [1..5]]; W:=VectorSpace(B,15);
    ev:=func<S|W![#({e[1],e[2]} meet S) eq 1 select 1 else 0:e in E]>;
    cuts:=[ev({i,j}):i,j in [1..6]|i lt j];
    tr:=W![((e[1] le 3) eq (e[2] le 3)) select 1 else 0:e in E];
    st:=ev({1}); sm:=st+W![e in {<1,6>,<2,5>,<3,4>} select 1 else 0:e in E];
    rk:=func<L|Dimension(sub<W|L>)>;     // patterns of Q_infty, R_0, tau_I
    // Lemma 4.3
    assert rk(cuts) eq 4 and rk(cuts cat [st]) eq 5;
    assert rk(cuts cat [sm,tr]) eq 6 and rk(cuts cat [st,tr]) eq 6;
    print "Lemma 4.3, Remark 5.7 and Proposition 6.3 passed.";
end procedure;

// Lemma 4.1 and equation (10) for F_2, I = {1,2,3}.
procedure CheckTropes()
    S<x,T>:=PolynomialRing(Q,2); R<u>:=PolynomialRing(Q);
    h:=[S!1,2*x,4*x^2-T]; sp:=[S!2,2*x,4*x^2-2*T,8*x^3-6*x*T];
    a:=AA[3]; I:={1,2,3};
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
    assert theta eq -20*(76*x^2+16*x*T+T^2+80*x-2*T-3);
    assert [z/lambdas[6]:z in lambdas] eq TropeRatios;
    gram:=Matrix(Q,3,3,[2*MonomialCoefficient(theta,x^2),MonomialCoefficient(theta,x*T),MonomialCoefficient(theta,x),
        MonomialCoefficient(theta,x*T),2*MonomialCoefficient(theta,T^2),MonomialCoefficient(theta,T),
        MonomialCoefficient(theta,x),MonomialCoefficient(theta,T),2*MonomialCoefficient(theta,S!1)]);
    assert Determinant(gram) ne 0;
    print "F_2, equations (7)-(10). Conic and six evaluation formulas passed.";
end procedure;

// Theorem A, Lemmas 3.1 and 3.3(b), and equation (6).
procedure CheckIdentities()
    F<T,x,m,d>:=FunctionField(Q,4);
    for fi in [1..3] do
        a:=AA[fi]; c:=CC[fi]; c0:=c*&*[2*z:z in a];
        e:=[(z^2+T)/(2*z):z in a];
        assert c*&*[2*z*x-z^2-T:z in a] eq c0*&*[x-ei:ei in e];
        assert &and[e[i]-e[j] eq (a[j]-a[i])*(T-a[i]*a[j])/(2*a[i]*a[j]):i,j in [1..6]|i ne j];
        // Coordinate changes: models (4) and (5) of the fiber at t = m/d
        assert d^6*&*[2*z*x/d-z^2-m/d:z in a] eq &*[2*z*x-z^2*d-m:z in a];
        assert (d/m)^6*&*[2*z*(m*x/d)-z^2-m/d:z in a]
               eq &*[2*z*x-1-z^2*(d/m):z in a];
        E:=[(m+z^2*d)/(2*z):z in a];
        assert &and[E[i]-E[j] eq (a[j]-a[i])*(m-a[i]*a[j]*d)/(2*a[i]*a[j]):i,j in [1..6]|i ne j];
        // Lemma 3.3(b), including the twist by c.
        assert c*x^6*&*[2*z/(2*x)-1:z in a] eq c*&*[x-z:z in a];
    end for;
    a:=AA[3];                                       // symmetry point P_{x_0} at x_0 = -4
    E:=[(m+z^2*d)/(2*z):z in a];
    assert &and[-4*d-E[i] eq -(m-a[i]*(-8-a[i])*d)/(2*a[i]):i in [1..6]];
    assert &*[2*z*x-z^2-T:z in a] eq                // Theorem A, the displayed equation
           (1+T-2*x)*(2*x+1+T)*(4*x+4+T)*(12*x+36+T)*(14*x+49+T)*(18*x+81+T);
    print "Models, root differences and symmetry section passed.";
end procedure;

// Section 8.4. The three bisections preceding Corollary 8.8.
procedure CheckJumps()
    R<T>:=PolynomialRing(Q); F<u>:=FunctionField(Q);
    // <family, nodes {i,j}, {k,l}, x_L, kappa, D_L, tau, w, branch points (finite)>
    data:=[<1,[1,2],[3,6],-(1/18)*(2*T+9),7/81,-7*T*(11*T+18),
             -126/(u^2+77),-126*u/(u^2+77),[Q|0,-18/11]>,
           <2,[1,4],[2,6],(1/36)*(T+756),24,14*(2646-5*T),
             (37044-u^2)/70,u,[Q|2646/5]>,
           <3,[1,4],[2,5],-(1/22)*(3*T+67),80/1331,-2*(7*T+6)*(7*T+39),
             -(6*u^2+78)/(7*u^2+14),u*(7*(-(6*u^2+78)/(7*u^2+14))+6),[Q|-6/7,-39/7]>];
    for dat in data do
        fi,ij,kl,xL,kappa,D,tau,w,br:=Explode(dat); a:=AA[fi]; c:=CC[fi];
        alphas:=[a[t[1]]*a[t[2]]:t in Pairs];
        f:=c*&*[2*z*xL-z^2-T:z in a];
        P1:=a[ij[1]]*a[ij[2]]; P2:=a[kl[1]]*a[kl[2]];
        assert f eq kappa^2*(T-P1)^2*(T-P2)^2*D;                       // factorization along the line
        onL:=[t:t in Pairs|Evaluate(xL,a[t[1]]*a[t[2]]) eq (a[t[1]]+a[t[2]])/2];
        assert onL eq [<ij[1],ij[2]>,<kl[1],kl[2]>];                                                // no third node
        assert Degree(D) eq #br and Seqset([rt[1]:rt in Roots(D)]) eq Seqset(br);   // simple finite branch points (and infinity if deg 1)
        assert &and[b notin alphas:b in br];                            // salient branch point
        assert Evaluate(D,tau) eq w^2;                                   // parametrization
    end for;
    print "Corollary 8.8. Three bisections and parametrizations passed.";
end procedure;

procedure CheckLocalData()
    // Remark 7.4. Common model at infinity.
    R<T>:=PolynomialRing(Q);
    assert &*[T-(z+4):z in AA[3]] eq (T^3-19*T)^2-900;
    assert CC[2]*&*[2*z*((4-T)/252)-1:z in AA[2]] eq ((T^3-19*T)^2-900)/36;
    // Corollary 1.1(b). residue classes at 23 and Chabauty data for F_1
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
    print "Remark 7.4 and Section 7.3. Infinity models and data at 23 passed.";
end procedure;

// Proposition 7.3 and Remark 7.5.
procedure CheckTorsion()
    assert [JacOrder(1,p):p in [11,17]] eq [80,368];
    assert GCD(80,368) eq 16 and 80 mod 17 ne 0 and 368 mod 11 ne 0;
    assert GCD(144,384) eq 48 and 144 mod 17 ne 0 and 384 mod 11 ne 0;
    for fi in [2,3] do
        assert [JacOrder(fi,p) : p in [11,17]] eq [144,384];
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
    print "Orders at 11 and 17. F_0 (80,368), F_1 and F_2 (144,384).";
    print "Orders at 29. F_1 at 2 gives 1120, F_2 at 10 gives 640.";
end procedure;

// Remark 6.7.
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

// Lemmas 8.9 and 8.10, Corollary 8.11. The fiber at T = 94/13.
procedure CheckStrongerJump()
    R<T>:=PolynomialRing(Q); a:=AA[3];
    D1:=-(3*T-22)*(3*T-14); D2:=2*(29*T-427)*(47*T-618);
    L1:=-(T+26)/8; L2:=-11*(T+1)/38;
    assert &*[2*z*L1-z^2-T:z in a] eq ((5/32)*(T-18)*(T+6))^2*D1;
    assert &*[2*z*L2-z^2-T:z in a] eq ((240/6859)*(T-18)*(T+1))^2*D2;
    assert [e:e in Pairs|Evaluate(L1,a[e[1]]*a[e[2]]) eq (a[e[1]]+a[e[2]])/2] eq [<1,4>,<3,6>];
    assert [e:e in Pairs|Evaluate(L2,a[e[1]]*a[e[2]]) eq (a[e[1]]+a[e[2]])/2] eq [<1,4>,<5,6>];
    assert #{R|-4,L1,L2} eq 3 and IsSquare(&*[2*z*(-4)-z^2-T:z in a]);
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
                      else Valuation(z,p) mod 2 : p in [-1,2,5,7,13,23,41],z in vals]);
    assert Determinant(mat) eq 1;
    assert mat eq Matrix(B,7,7,[0,0,0,1,1,1,1, 1,1,0,1,0,0,1, 0,1,1,1,0,0,1,
                 1,1,1,0,1,0,1, 0,1,1,0,1,0,1, 0,1,1,0,0,0,1, 0,1,1,0,0,0,0]);
    // Move W_4 to infinity. The common index of the four collisions is 6.
    for dat in [<211,1>,<37,2>,<43,3>,<107,5>] do
        p,i:=Explode(dat);
        assert IsPrime(p) and 13 mod p ne 0 and p gt 7;
        assert [e:e in Pairs|Valuation(t0-a[e[1]]*a[e[2]],p) gt 0] eq [<i,6>];
        assert Valuation(t0-a[i]*a[6],p) eq 1;
    end for;
    print "Corollary 8.11. Seven independent classes and four collisions at 94/13 passed.";
end procedure;

procedure RunChecks()
    print "Magma version:", GetVersion();
    CheckIdentities();
    CheckTropes();
    CheckGeometry();
    CheckSearch45();
    for fi in [1..3] do CheckFamily(fi); end for;
    for fi in [1..3] do CheckCharacters(fi); end for;
    CheckTorsion();
    CheckLocalData();
    CheckJumps();
    CheckStrongerJump();
    print "ALL MAGMA CHECKS PASSED.";
end procedure;
RunChecks();
