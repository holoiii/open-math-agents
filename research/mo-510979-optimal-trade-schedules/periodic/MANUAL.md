# Optimal Pokémon trading schedules in every odd dimension at least five

JetfiRex posed the question in [MathOverflow 510979](https://mathoverflow.net/questions/510979). Alexander H gave the repeating odd-circle sweep as a near-optimal construction in the [Math Stack Exchange discussion](https://math.stackexchange.com/questions/5134286). The construction here uses an initial segment of that sweep and replaces its ending with twelve matchings. The original Lean statement is due to @OriRune.

## Prefix and required destinations

Use physical boxes numbered from 0 to $n-1$, with all physical arithmetic modulo $n=2m+1$. For $n\ge21$, perform $(m-3)n$ swaps. Swap $t$, starting at zero, uses boxes $2t$ and $2t+1$. After the prefix, the token in box $a$ needs exactly the next $d$ sites in the indicated direction.

| Physical $a$ | Signed $d$ |
| --- | ---: |
| Even and $a<n-7$ | 7 |
| Even and $a\ge n-7$ | 6 |
| Odd and $a<6$ | −6 |
| Odd and $a\ge6$ | −5 |

For a proof, use the moving coordinate $u=\text{box}-2t\pmod n$. One step sends $u$ to $\operatorname{swap}_{0,1}(u)-2\pmod n$. On even coordinates $u=2j$ this decrements $j$ modulo $m+1$. On odd coordinates $u=2j+1$ it decrements $j$ modulo $m$. The token makes a physical right move precisely when its even coordinate is zero and a physical left move precisely when its odd coordinate is one. For $T=(m-3)(2m+1)$, an even token ending with coordinate $2j$ therefore has made $2m-7+[j\ge m-3]$ moves. An odd token ending with coordinate $2j+1$ has made $2m-6+[j\ge3]$ moves. One may read both counts backwards from the terminal $j$, counting occurrences of zero in $j+1,\ldots,j+T$ modulo the appropriate cycle size. The final physical and moving coordinates agree because $n\mid2T$. This proves the table and shows that every prefix arrival was fresh.

## Twelve finite matchings

For each applicable size construct a circular word of physical columns. Column $a$ contains its signed demand $d(a)$ and integers $M_1(a),\ldots,M_{12}(a)\in[-7,7]$. The entries are in `certificates.json`, keyed first by 21 or 23, then by seed size. Each subkey stores a list of twelve signed rows indexed by physical site. A zero holds the token. A nonzero $M_t(a)=h$ swaps site $a$ with $a+h\pmod n$. Within each row all edges are disjoint, so they can be executed in any order.

The following two checks involve only circular words of eight consecutive columns.

1. In an eight-column window numbered locally $0,\ldots,7$, every $h=M_t(0)>0$ obeys $M_t(h)=-h$. Every $h=M_t(7)<0$ obeys $M_t(7+h)=-h$. Testing every window proves that each global row is a matching.
2. Start at local position zero when its demand is positive, or local position seven when its demand is negative. Trace $x\leftarrow x+M_t(x)$ for twelve rows. The trace remains in the window. After consecutive equal values are collapsed, the sorted trace is precisely the interval from the starting point to the starting point plus its signed demand, including both endpoints, each once. This proves that the routed token sees all and only its outstanding destinations.

The supplied ordinary Python verifier `certificate.py` does these checks using integer addition, array lookup and sorting. Its numerical input is just the matching edges of the two original seeds. It also separately simulates every physical swap for the four seed sizes and confirms that exactly $n(n-1)/2$ swaps are made. Running it regenerates the signed rows in `certificates.json`.

## Why two finite words suffice for all large sizes

For each of $n_0=25,27$, write $W$ for the corresponding marked word, indexed $0,\ldots,n_0-1$. The explicit numerical equality
$$
(W_7,\ldots,W_{13})=(W_{11},\ldots,W_{17})
$$
includes every signed demand and every matching entry. Let $B=(W_7,W_8,W_9,W_{10})$. For $r\ge0$, insert $r$ copies of $B$ before position 7. Its length is $n_0+4r$. The signed demands are still exactly those of the prefix table. Sites before 7 are unchanged. Every inserted odd site lies above 5, and every inserted even site lies below $n-7$. Shifting the part after the insertion by $4r$ preserves parity and the threshold for the last even sites. All original odd sites in this suffix already exceeded 5.

Every length-eight circular window in the longer word occurs in $W$. Indeed, set $v_i=(W_i,\ldots,W_{i+6})$ with indices modulo $n_0$. Consecutive vertices in the list $v_0,v_1,\ldots,v_{n_0}=v_0$ overlap in six symbols and determine the length-eight window starting at $i$. Since $v_7=v_{11}$, the four steps beginning at 7 form a closed walk. Inserting extra copies of this closed walk adds only length-eight windows already present. The first symbol of each consecutive vertex gives exactly the specified pumped word. Both tests from the preceding section therefore hold for every $r$.

The original seed lengths 21 and 23 work directly. To obtain the 25 and 27 tables from their 21 and 23 edge lists, insert one copy of physical columns 5 through 8 immediately before physical column 5, then mark the new columns according to the prefix table at the new size. The verifier checks the result directly. The separate schedules `../fresh5.txt` through `../fresh19.txt` cover the eight smaller odd cases.

Every exchange in each resulting schedule contributes two fresh box–token pairs. Initially there are $n$, and completeness means there are $n^2$ at the end. This yields exactly $n(n-1)/2$ exchanges. Every possible exchange introduces at most two such pairs, proving optimality.

## Reproduce

Run `python certificate.py` in this directory. The JSON SHA-256 is `4a4578aaaa62038bb37339e80a3fbedfcec35a1bd8b3ade4aaa5d5ce3b0f2887`. Neither the proof nor verification requires a SAT solver. The solver was used to discover the two edge lists. Their SHA-256 digests are `64d91a2b9e33f974b6e7d0f970d104b32dbb93c31bc50998940092c7c870d5c9` for 21 and `e2046d2873dcbe2c37b37ebfe77f899638aed3d2fa68be9fcde509d84cd7f060` for 23.
