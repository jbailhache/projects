#!/bin/sh

for f in arith extensionality ext-np fac fact grandparent-v10 int lob ltn mockingbird monoid mpn mp mu paradoxes preuve_imp_p1_p1_court prop-v10 rep safe_logic skk
do
    echo "Comparaison pour $f"
    ./pl-v12 $f.prf > /tmp/without_f.out
    ./pl-v12 -f $f.prf > /tmp/with_f.out
    diff /tmp/without_f.out /tmp/with_f.out
    echo
done

