# Logique démonstrative : notions de référence

Nov 28, 2026 · @Jacques

## Présentation initiale

**La logique démonstrative**

La logique démonstrative est un formalisme pour représenter des démonstrations dans des systèmes formels. Une démonstration est une expression qui démontre la vérité d'une proposition dans un système formel donné qui formalise une théorie. En logique démonstrative, une proposition est une égalité entre deux termes. Les expressions de la logique démonstrative sont à la fois des termes et des démonstrations. Cela ne signifie pas que certaines expressions de logique démonstrative sont des termes et d'autres sont des démonstrations, mais TOUTE expression de la logique démonstrative est A LA FOIS un terme et une démonstration. Un terme x est identifié à la démonstration de la proposition x = x. Les expressions de la logique démonstrative sont appelées "démonstrations".

la logique démonstrative est un formalisme fonctionnel, comme la logique combinatoire et le lambda-calcul. Comme dans ces formalismes, l'application d'une fonction f à un argument a est notée f a et (f a) b peut être écrit plus simplement f a b qui signifie : d'abord appliquer f à a, puis appliquer la fonction résultante à b. Mais si on veut appliquer une fonction f à un argument a, et ensuite appliquer une autre fonction g au résultat, on doit l'écrire g (f a). On peut aussi l'écrire g : f a. Le ":" est comme une "(" avec une ")" implicite.

La logique démonstrative utilise les indices de De Bruijn pour représenter les variables. Une fonction avec une variable est représentée par une expression de la forme \[ ... \* ... \* ... \] où \* représente la variable (qui peut apparaître avec 0, 1 ou plusieurs occurences). Par exemple, une fonction qui applique son argument à lui-même est écrite \[ \* \* \] et quand on l'applique à un argument a on a l'égalité \[ \* \* \] a = a a. Une fonction à deux variables est représentée par une fonction à une variable qui donne, quand on l'applique à un premier argument, une autre fonction à une variable qui donne, quand on l'applique au second argument, le résultat final. Une telle fonction s'écrit \[\[ ... '\* ... \* ... \]\] où '\* sera remplacé par le premier argument et \* sera remplacé par le second argument. Ainsi \* correspond à l'indice de De Bruijn 1, '\* à 2, ''\* à 3 et ainsi de suite.

A ce stade, le formalisme équivaut au lambda calcul ou à la logique combinatoire. Nous allons maintenant l'étendre.

Tout d'abord, nous allons ajouter la notion de symbole. Un symbole est un objet élémentaire dont les propriétés sont définies par des axiomes qui se présentent sous la forme d'égalités posées comme vraies. Un symbole est représenté par une lettre ou une suite de lettres, chiffres, et éventuellement certains caractères spéciaux.

Nous avons vu que les expressions de la logique démonstrative représentent des démonstrations. Les démonstrations les plus simples sont les axiomes du système. Etant donné que les propositions de la logique démonstrative sont des égalités, un axiome est de la forme a = b. Donc l'expression de la logique démonstrative (ou la démonstration) a = b représente l'axiome affirmant l'égalité entre a et b. Evidemment, l'opérateur "=" ne peut être utilisé que dans les axiomes, sinon on pourrait démontrer n'importe quoi !

Toute expression de la logique démonstrative peut être vue comme une démonstration qui démontre la vérité d'une proposition appelée conclusion de la démonstration, qui est une égalité entre deux termes (qui sont aussi des expressions de la logique démonstrative). Etant donnée une expression quelconque x de la logique démonstrative, on peut déterminer quelle égalité elle démontre. Plus précisément, il existe deux fonctions calculables "left" et "right" qui calculent les termes de l'égalité démontrée par la démonstration considérée : x démontre left(x) = right(x). Par exemple on a left(a=b) = a et right(a=b) = b, donc a=b démontre que a est égal à b.

Dans les théories basées sur l'égalité, il y a souvent 3 règles représentant les propriétés de l'égalité :

- la réflexivité : a = a
- la symétrie : a = b => b = a
- la transitivité : a = b & b = c => a = c

En logique démonstrative, la règle de réflexivité est inutile car, comme nous l'avons vu, tout terme a est aussi une démonstration de la proposition a = a.

En logique démonstrative, la transitivité est généralisée : s'il y a un terme commun dans deux égalités, les deux autres termes sont égaux :

- a = b & a = c => b = c
- a = b & b = c => a = c
- a = b & c = a => b = c
- a = b & c = b => a = c

On doit aussi pouvoir démontrer l'égalité entre une expression et sa forme réduite, par exemple \[\* \*\] a = a a. On pourrait introduire un opérateur spécifique pour cela, mais nous allons plutôt modifier la transitivité de sorte que, par exemple, si a = b, et c = d, et a et c se réduisent à un même terme, alors b = d. Cet opérateur est appelé "transitivité généralisée avec réduction". Il s'écrit x ; y. Par exemple, si x démontre a = b, et y démontre c = d, et a et c se réduisent à un même terme, alors x ; y démontre b = d.

Si x démontre a = b, on pourrait vouloir la conclusion en forme réduite c = d où a se réduit à c et b se réduit à d. On peut faire ça avec la démonstration "c ; a = b ; d" mais on doit indiquer explicitement c et d. Pour simplifier l'écriture de la démonstration, l'opérateur "$" est introduit : si x démontre a = b, alors $x démontre c = d, où a se réduit à c et b se réduit à d.

En résumé, une démonstration peut être :

- Un symbole
- \* (la variable)
- 'x où x est une démonstration
- &#91;x\] où x est une démonstration
- $x où x est une démonstration
- x y (application) où x et y sont des démonstrations
- x ; y où x et y sont des démonstrations
- x = y (axiome) où x et y sont des démonstrations

Les termes gauche (left) et droit (right) de la conclusion d'une démonstration sont définis de la façon suivante :

- Si x est un symbole ou la variable "\*", alors left(x) = x et right(x) = x, ce qui signifie que x démontre x = x.
- left('x) = 'left(x) ; right('x) = 'right(x)
- left(\[x\]) = \[left(x)\] ; right(\[x\]) = \[right(x)\]
- left($x) = red(left(x)) ; right($x) = red(right(x))
- left(x y) = left(x) left(y) ; right(x y) = right(x) right(y)
- si x démontre a = b et y démontre c = d et a ou b est équivalent à c ou d, alors x ; y démontre l'égalité des deux autres termes, deux termes étant équivalents s'ils sont égaux, ou s'ils se réduisent à un même terme, ou si l'un d'eux se réduit à l'autre. Si aucun de ces cas ne s'applique, x ; y démontre x ; y = x ; y.
- left(a = b) = a ; right(a = b) = b

Ces opérateurs peuvent être vus comme des règles logiques, où x démontre a = b et y démontre c = d :

- s : |- s = s
- \* : |- \* = \*
- ' : a = b |- 'a = 'b
- &#91;\] : a = b |- \[a\] = \[b\]
- $ : a = b |- red(a) = red(b)
- () : a = b, c = d |- a c = b d
- ; : a = b, c = d, red(a) = red(c) |- b = d
- ; : a = b, c = d, red(b) = red(c) |- a = d
- ; : a = b, c = d, red(a) = red(d) |- b = c
- ; : a = b, c = d, red(b) = red(d) |- a = c

Les indices de De Bruijn sont efficaces et théoriquement satisfaisants, mais les expressions utilisant cette notation ne sont pas toujours faciles à écrire et à lire. On peut préférer écrire des expressions avec des variables nommées comme en lambda-calcul, et les convertir en indices de De Bruijn. La notation "^x y" représente la démonstration obtenue par "abstraction" du symbole x (qui joue le rôle d'une variable du lambda-calcul) de la démonstration y. Par exemple, la fonction identité peut être représentée soit par "^x x" soit par "\[\*\]".

On a aussi besoin d'une notation pour écrire une définition, pour donner un nom à une démonstration et ensuite utiliser ce nom dans d'autres démonstrations au lieu d'écrire la définition complète chaque fois qu'on a besoin de l'utiliser. On peut donner globalement un nom à une démonstration avec la notation "& nom démonstration".

Nous avons vu qu'en logique démonstrative, toutes les propositions sont des égalités. Mais comment représenter une proposition qui n'est pas une égalité ? Une convention possible consiste à représenter la vérité d'une proposition par l'égalité avec un terme donné, par exemple l'identité \[\*\]. Avec cette convention, l'implication peut être représentée par l'application, et on a automatiquement la règle du modus ponens : si p q = \[\*\] et p = \[\*\] alors q = \[\*\].

## Objections soulevées

L'analyse de cette présentation a soulevé les points suivants :

- **Statut de `;` quand il échoue.** Que devient `x ; y` quand aucun des quatre cas de transitivité ne s'applique ? Une expression est-elle alors encore une démonstration ?
- **Déterminisme.** Plusieurs cas de `;` peuvent s'appliquer en même temps : quelle est la conclusion, et est-elle unique ?
- **Quantification.** Comment exprimer « pour tout », et comment obtenir des instances, sans types ?
- **Décidabilité de l'équivalence.** Pour savoir qu'un cas de `;` échoue, il faut décider que deux termes ne sont pas équivalents. Si la réduction peut ne pas terminer, `left` et `right` ne sont pas totalement calculables.
- **Cohérence d'un calcul sans types.** Risque de paradoxe de Curry, besoin de confluence (Church-Rosser) et de solidité démontrées, absence de fragment normalisant (voir les sections de notions ci-dessous).

## Précisions de l'auteur

Suite à ces objections, l'auteur a apporté les précisions suivantes :

- Chaque expression a une **conclusion unique** `(left, right)`.
- Quand `;` échoue, `x ; y` démontre `x ; y = x ; y` (conclusion triviale mais valide).
- Ordre de priorité des quatre cas de `;` : `a ≡ c`, puis `b ≡ c`, puis `a ≡ d`, puis `b ≡ d`, ce qui règle le déterminisme.
- `a = b` construit un **axiome** de conclusion `(a, b)`.
- Le système est un **méta-formalisme** : les logiques particulières, dont la logique classique, s'y définissent par des axiomes et restent à élaborer.
- **Quantification** : `^x a = ^x b`, dont les instances s'obtiennent par application. L'abstraction « rentre à l'intérieur » des axiomes : `^x a = ^x b` s'écrit aussi `^x (a = b)`, et `^` se lit « lambda » ou « pour tout » selon le cas.

Les sections suivantes développent ces points.

## Vos précisions : ce qu'elles règlent

Vos précisions règlent trois objections soulevées dans l'analyse précédente :

- **Toute expression est bien une démonstration.** Quand `;` échoue, `x ; y` démontre `x ; y = x ; y`. C'est une conclusion triviale mais valide, donc la solidité n'est pas menacée.
- **Le déterminisme est réglé** par l'ordre de priorité des quatre cas de `;`.
- **La quantification** par `^x a = ^x b` est cohérente. Les instances s'obtiennent par application : `(^x a = ^x b) t` donne a\[t/x\] = b\[t/x\] après réduction. Le quantificateur porte sur tous les termes, puisqu'il n'y a pas de types.

Il reste une difficulté : pour savoir que `;` a échoué, il faut décider que deux termes ne sont **pas** équivalents. Si la réduction peut ne pas terminer, left et right ne sont donc pas totalement calculables. Plusieurs des notions ci-dessous éclairent ce point.

## Le paradoxe de Curry

Le paradoxe de Curry est une façon de prouver n'importe quelle proposition q à partir de trois ingrédients :

1. **L'auto-référence** : une phrase C qui dit « si C alors q ».
2. **Le modus ponens.**
3. **L'introduction de l'implication** : raisonner sous hypothèse, puis conclure « A ⇒ B ».

La preuve se déroule ainsi :

- Supposons C. Alors C dit « C ⇒ q », donc par modus ponens q.
- En déchargeant l'hypothèse, on a prouvé C ⇒ q, c'est-à-dire C.
- Donc q, pour tout q.

Dans le λ-calcul non typé, l'auto-référence est disponible : avec un combinateur de point fixe Y, le terme r = Y (λx. x q) vérifie r = r q. Dans la logique démonstrative, l'implication est l'application et l'auto-application est permise, donc r existe. Il manque seulement l'ingrédient 3, et c'est ce qui protège le système aujourd'hui. Si un théorème de déduction est ajouté un jour, ce paradoxe devra être traité.

## Un théorème de métathéorie

Un théorème de métathéorie est un théorème **sur** le système formel, démontré de l'extérieur, et non un théorème **dans** le système. Les exemples classiques sont :

- **La cohérence** : on ne peut pas tout démontrer.
- **La solidité** : tout ce qui est démontré est vrai dans les modèles.
- **La complétude** : tout ce qui est vrai est démontrable.
- **La décidabilité** : un algorithme vérifie qu'une preuve est correcte.

Pour la logique démonstrative, des exemples seraient « left et right sont des fonctions totales calculables » ou « si x est une démonstration, alors left(x) = right(x) dans tout modèle des axiomes ». Ce sont des énoncés sur la logique démonstrative, prouvés dans un cadre ordinaire (mathématiques usuelles).

## Church-Rosser

Church-Rosser est la propriété de **confluence** de la β-réduction : si un terme M se réduit en N₁ et aussi en N₂, alors il existe un terme P auquel N₁ et N₂ se réduisent tous deux.

Elle a trois conséquences utiles ici :

- **Les formes normales sont uniques** : red(a) est bien défini quand elle existe.
- **« Équivalents » a un sens clair** : « se réduisent à un même terme » coïncide avec « sont convertibles par une chaîne de réductions et d'expansions ».
- **Le λ-calcul sans axiomes est cohérent** : par exemple `[*]` et `[[ '* ]]` ont deux formes normales distinctes, donc ne sont pas égaux.

La confluence ne donne pas la terminaison. Un terme peut être sans forme normale, par exemple `[* *] [* *]`.

## Un fragment typé ou normalisant

Un fragment est un sous-ensemble de termes bien choisi. Il est **normalisant** si toute réduction y termine. Dans un tel fragment, l'équivalence se décide en réduisant les deux termes en forme normale et en les comparant. Alors `red`, left et right deviennent totales et la vérification d'une preuve devient décidable.

Une manière classique de l'obtenir est le **typage**. Le λ-calcul simplement typé est fortement normalisant. Le prix à payer est qu'on ne peut plus typer l'auto-application `[* *]` ni Y. Le paradoxe de Curry disparaît, mais le formalisme perd la puissance de calcul universelle. Il existe des compromis plus riches (système F, calcul des constructions), mais les types y deviennent plus complexes.

## Curry-Howard

Curry-Howard est une correspondance entre logique et programmation :

| Logique | Programmation typée |
| --- | --- |
| proposition | type |
| démonstration | terme (programme) |
| A ⇒ B | type fonction A → B |
| modus ponens | application |
| introduction de ⇒ | abstraction λ |
| simplification d'une preuve | évaluation du programme |

La logique démonstrative est voisine mais différente. Comme dans Curry-Howard, preuves et termes partagent une syntaxe. En revanche, elle n'a pas de types : la « proposition » démontrée est la paire (left, right), calculée à partir de la preuve elle-même, et c'est toujours une égalité.

## Un système de types purs (PTS)

Un système de types purs est un cadre général, dû à Barendregt, qui unifie plusieurs systèmes typés : le λ-calcul simplement typé, le système F, le calcul des constructions. On le paramètre par :

- un ensemble de **sortes** (comme `Type` et `Prop`),
- des **axiomes** entre sortes,
- des **règles** qui disent quels produits dépendants Π sont autorisés.

Sa particularité est que **termes et types ont la même syntaxe**, et qu'une règle de conversion dit « si t : A et A est convertible à B, alors t : B ».

L'analogie avec la logique démonstrative est frappante : une seule syntaxe pour termes et preuves, et la conversion implicite dans `;`. La différence est que les PTS ont un jugement de typage séparé (t : A), alors que dans la logique démonstrative c'est la paire (left, right) qui joue ce rôle.

## Définition formelle de left, right et red

Cette section fixe les définitions. Les choix de conception que j'ai dû faire sont signalés par **(choix)** : dites-moi s'ils ne correspondent pas à votre intention.

### 1. Expressions, décalage, substitution, réduction

Il n'y a qu'une seule catégorie syntaxique : toute expression est à la fois un terme et une démonstration, comme dans votre énoncé.

```
E ::= s | * | 'E | [E] | $E | E E | E ; E | E = E
```

**Précédence**, de la plus forte à la plus faible : `$` et `'` (préfixes), application, `=`, puis `;`. L'opérateur `;` est associatif à gauche : `x ; y ; z` se lit `(x ; y) ; z`. Ainsi `c ; a = b ; d` se lit `(c ; (a = b)) ; d`, et `$x y` se lit `($x) y`.

Les variables sont des indices de De Bruijn : `*` est l'indice 1, `'*` l'indice 2, `''*` l'indice 3, etc. L'abstraction `[t]` lie l'indice 1 de t.

**Décalage.** `'E` est le sucre syntaxique de « incrémenter les indices libres de E ». C'est une opération syntaxique évaluée immédiatement, pas une règle de réécriture. Avec un seuil c (au départ 1) :

- `↑c(n) = n` si n < c, et `n + 1` si n ≥ c
- `↑c([t]) = [↑c+1(t)]`
- `↑c(t u) = ↑c(t) ↑c(u)`, et de même, structurellement, pour `$`, `;` et `=`
- `↑c(s) = s` pour un symbole s

**Substitution.** `t{k := u}` remplace l'indice k par u et décrémente les indices supérieurs à k :

- `n{k := u} = n - 1` si n > k, `↑(u)` appliqué k-1 fois si n = k, et `n` si n < k
- `[t]{k := u} = [t{k+1 := u}]`
- `(t v){k := u} = t{k := u} v{k := u}`, et structurellement pour `$`, `;`, `=` ; `s{k := u} = s`

**Réduction.** Les règles sont la β-réduction `[t] u → t{1 := u}` et l'η-réduction `[ 't * ] → t` (une fonction qui se contente d'appliquer t à son argument est égale à t). Elles s'appliquent dans toute sous-expression (sous `[ ]`, dans les arguments de `$`, `;`, `=`). Les constructeurs `$`, `;` et `=` sont inertes : aucune règle ne les réécrit. Choix retenu : βη.

- `red(t)` est la forme normale βη de t, si elle existe : on calcule la forme normale β en ordre normal (le rédex le plus à gauche et le plus externe d'abord), puis on contracte les η-rédex. Classiquement, un terme a une forme normale βη si et seulement s'il a une forme normale β. Sinon `red(t)` est indéfinie.
- `a ≡ c` signifie que a et c ont un réduct commun (par β et η) : il existe P tel que a →\* P et c →\* P. Cela couvre le cas où l'un se réduit à l'autre.

Comme les constructeurs inertes ne créent pas de rédex, la réduction βη reste confluente (Church-Rosser) : la forme normale est unique et `≡` coïncide avec la βη-convertibilité.

### 2. left et right

Les deux fonctions sont définies ensemble par récursion structurelle : `concl(x) = (left(x), right(x))`.

| Expression x | left(x) | right(x) |
| --- | --- | --- |
| symbole `s` | `s` | `s` |
| `*` | `*` | `*` |
| `'x` | `'left(x)` | `'right(x)` |
| `[x]` | `[left(x)]` | `[right(x)]` |
| `$x` | `red(left(x))` | `red(right(x))` |
| `x y` | `left(x) left(y)` | `right(x) right(y)` |
| `a = b` | `a` | `b` |
| `x ; y` | voir ci-dessous | voir ci-dessous |

Pour `x ; y`, posons (a, b) = concl(x) et (c, d) = concl(y). Le premier cas applicable donne la conclusion :

1. si `a ≡ c` : (b, d)
2. sinon, si `b ≡ c` : (a, d)
3. sinon, si `a ≡ d` : (b, c)
4. sinon, si `b ≡ d` : (a, c)
5. sinon : (`x ; y`, `x ; y`). La transitivité a échoué, et l'expression se démontre elle-même. On dit qu'elle est **bloquée**.

**(choix)** Dans `a = b`, a et b sont des expressions quelconques, comme dans votre grammaire. left et right peuvent donc contenir `=`, `;` ou `$` : ils sont alors traités comme des constructeurs inertes par la réduction.

**Où les fonctions sont partielles.** Seul `$` peut rendre une conclusion indéfinie, quand red n'existe pas. Les tests `≡` de `;` ne la rendent pas indéfinie : pour des conclusions définies, le premier cas applicable est mathématiquement bien déterminé. En revanche, on ne peut pas toujours le calculer : si a ≡ c, la recherche d'un réduct commun aboutit, sinon elle peut ne pas terminer, et le cas 5 exige de décider un échec.

### 3. Propriétés à démontrer

1. **Déterminisme.** left et right sont des fonctions (partielles) : l'ordre de priorité des cas 1 à 5 ne laisse aucun choix.
2. **Termes purs.** Si x ne contient ni `$`, ni `;`, ni `=`, alors left(x) = right(x) = x, donc x démontre x = x (récurrence structurelle). Cela n'est pas vrai de toute expression : `a = b` démontre a = b, pas (a = b) = (a = b). Une expression bloquée vérifie aussi left = right = elle-même.
3. **Solidité.** Si left(x) et right(x) sont définies, l'égalité left(x) = right(x) est dérivable dans la théorie équationnelle du λ-calcul (βη-conversion, congruence, règle ξ) augmentée des axiomes `a = b` qui figurent dans x, les variables libres étant lues comme universellement quantifiées. Preuve par récurrence : `'x` est un affaiblissement, `[x]` la règle ξ, `x y` la congruence, `$x` la βη-conversion, les cas 1 à 4 de `;` la transitivité modulo conversion, le cas 5 la réflexivité.
4. **Confluence.** La βη-réduction avec constructeurs inertes est confluente, donc red est bien définie et `≡` est la βη-convertibilité.

### 4. Variante totale à budget

Pour rendre left et right totales et la vérification décidable, on remplace red et `≡` par des versions bornées :

- `red_n(t)` effectue au plus n étapes de réduction βη (le rédex β le plus externe et le plus à gauche d'abord, puis les η-rédex), et s'arrête avant si une forme normale est atteinte.
- `a ≡_n c` signifie `red_n(a) = red_n(c)` (égalité syntaxique).
- `$` utilise `red_n`, et `;` utilise `≡_n`.

La solidité est conservée, car tout réduct de t est convertible à t. En revanche, le test est incomplet : certaines égalités vraies sont manquées si n est trop petit. Un budget plus grand peut aussi changer la conclusion d'une expression, en la faisant passer d'un cas de priorité basse à un cas de priorité plus haute, ou d'un blocage à une conclusion. Le budget n est donc soit un paramètre global du système, soit porté par les opérateurs eux-mêmes (`$_n`, `;_n`).

### 5. Exemples

Dans tous les exemples, a, b, c, f, g et t sont des symboles distincts. Les parenthèses sont ajoutées pour lever toute ambiguïté de précédence.

| Expression | Conclusion (left, right) | Pourquoi |
| --- | --- | --- |
| `a = b` | (`a`, `b`) | axiome |
| `(a = b) ; (b = c)` | (`a`, `c`) | transitivité : cas 2, car b ≡ b |
| `b ; (a = b)` | (`b`, `a`) | symétrie : cas 3, car b ≡ b ; `b` est un terme pur, il se démontre lui-même |
| `([* *] t) ; (t t)` | (`[* *] t`, `t t`) | réduction : cas 1, car les deux côtés gauches ont pour forme normale `t t` |
| `$([f * = g *] t)` | (`f t`, `g t`) | instanciation d'un axiome universel : la conclusion de `[f * = g *] t` est (`[f *] t`, `[g *] t`), que `$` réduit |
| `a ; b` | (`a ; b`, `a ; b`) | aucun cas ne s'applique : l'expression est bloquée |

### 6. Points à trancher

- Décidé : précédence décroissante `$`, puis `=`, puis `;`. Le placement de l'application entre `$` et `=`, et l'associativité à gauche de `;`, sont des compléments à confirmer.
- Décidé : βη. La règle η ajoute l'extensionnalité pour les fonctions.
- Décidé : version partielle (section 2) ; la version à budget (section 4) reste une variante possible.
- Décidé : les arguments de `=` sont des expressions quelconques. left et right peuvent donc contenir des nœuds inertes `=`, `;` ou `$`.

## Théorème de solidité

Ce théorème dit que toute conclusion calculée par left et right est une conséquence des axiomes de la démonstration. Il porte sur la version partielle (section 2) ; la preuve est la même pour la version à budget.

### Théorie engendrée par des axiomes

Pour un ensemble A de paires d'expressions (a, b), appelées axiomes, `=_A` est la plus petite relation sur les expressions qui :

- est une relation d'équivalence,
- contient la βη-convertibilité (la plus petite équivalence contenant `→β` et `→η`),
- contient chaque paire de A,
- est stable par abstraction (`t =_A t'` entraîne `[t] =_A [t']`), par application dans chacun des deux arguments, par décalage (`t =_A t'` entraîne `↑t =_A ↑t'`) et par les constructeurs `$`, `;`, `=`.

La stabilité par décalage fait des axiomes à indices libres des schémas valables dans tout contexte plus large. On pourrait aussi imposer la stabilité par substitution, pour lire les variables libres comme universellement quantifiées. La preuve ci-dessous n'en a pas besoin : elle établit la dérivabilité dans la plus petite théorie, donc a fortiori dans toute théorie plus grande.

**Deux écritures d'un axiome universel.** `^x a = ^x b` et `^x (a = b)` ont la même conclusion, (`[a]`, `[b]`), mais n'affirment pas la même paire : la première affirme la paire close (`[a]`, `[b]`), la seconde la paire ouverte (a, b), où l'indice de x est libre. Les deux sont équivalentes dans `=_A`. De la paire ouverte, la stabilité par abstraction donne `[a] =_A [b]`. Réciproquement, de `[a] =_A [b]` on obtient par décalage `↑[a] =_A ↑[b]`, puis, en appliquant à `*` et en réduisant par β, `a =_A b`. La notation `^x (a = b)` est donc compatible avec la définition de `Ax` (où `Ax([x]) = Ax(x)`) : l'abstraction se lit « pour tout » dès que son corps est un axiome.

### Axiomes d'une expression

`Ax(x)` est l'ensemble des axiomes que x affirme :

- `Ax(s) = Ax(*) = ∅`
- `Ax('x) = Ax([x]) = Ax($x) = Ax(x)`
- `Ax(x y) = Ax(x ; y) = Ax(x) ∪ Ax(y)`
- `Ax(a = b) = {(a, b)}`

Les `=` qui apparaissent à l'intérieur de a ou de b ne sont pas affirmés : ce sont des nœuds inertes de termes.

### Énoncé et preuve

**Théorème (solidité).** Soit x une expression dont la conclusion (l, r) = concl(x) est définie. Alors `l =_Ax(x) r`.

**Démonstration.** Par récurrence structurelle sur x. On pose A = Ax(x). Si y est une sous-expression de x, alors `Ax(y) ⊆ A`, donc `=_Ax(y)` est incluse dans `=_A` : les hypothèses de récurrence valent pour A. On note (l₀, r₀) la conclusion de la sous-expression directe, quand il n'y en a qu'une.

- **Symbole ou `*`** : l = r, par réflexivité.
- **`'x`** : par hypothèse `l₀ =_A r₀`, et (l, r) = (↑l₀, ↑r₀) ; on conclut par stabilité par décalage.
- **`[x]`** : (l, r) = (\[l₀\], \[r₀\]) ; stabilité par abstraction.
- **`x y`** : (l, r) = (l\_x l\_y, r\_x r\_y). Par stabilité par application dans chaque argument et transitivité : `l_x l_y =_A r_x l_y =_A r_x r_y`.
- **`$x`** : (l, r) = (red(l₀), red(r₀)). Comme red(l₀) est un réduct de l₀, on a `red(l₀) =_A l₀`, et de même `red(r₀) =_A r₀`. Avec `l₀ =_A r₀`, on conclut.
- **`a = b`** : (l, r) = (a, b), et la paire (a, b) est dans `Ax(a = b)`.
- **`x ; y`** : soit (a, b) = concl(x) et (c, d) = concl(y), avec `a =_A b` et `c =_A d`. Quand deux termes ont un réduct commun, ils sont convertibles, donc `=_A`-égaux. Selon le premier cas applicable :
  1. `a ≡ c`, conclusion (b, d) : `b =_A a =_A c =_A d`.
  2. `b ≡ c`, conclusion (a, d) : `a =_A b =_A c =_A d`.
  3. `a ≡ d`, conclusion (b, c) : `b =_A a =_A d =_A c`.
  4. `b ≡ d`, conclusion (a, c) : `a =_A b =_A d =_A c`.
  5. aucun cas, conclusion (`x ; y`, `x ; y`) : réflexivité.

Ce qui achève la récurrence. ∎

### Remarques

- **La confluence n'intervient pas.** On utilise seulement que `≡` implique la convertibilité, ce qui est immédiat : un réduct commun relie les deux termes.
- **Variante à budget.** La preuve est identique, car `red_n(t)` est un réduct de t et `a ≡_n c` implique `a ≡ c`.
- **Bonne définition.** Les tests `≡` n'ont pas besoin d'être décidables pour que concl soit une fonction : « premier cas applicable » est une propriété mathématique. Seul `$` peut rendre concl indéfinie.
- **Solidité sémantique.** Par la solidité usuelle de la logique équationnelle (résultat classique, non redémontré ici), l'égalité l = r est vraie dans tout modèle extensionnel du λ-calcul, les constructeurs inertes étant interprétés par des opérations quelconques, qui vérifie les axiomes de `Ax(x)`.
- **Pas de complétude.** La réciproque (toute égalité vraie est démontrable) n'est pas affirmée.

## Théorème de confluence

**Théorème.** La relation `→`, union de `→β` et `→η` sur les expressions, est confluente : si `t ↠ u` et `t ↠ v`, il existe w tel que `u ↠ w` et `v ↠ w`. Ici `↠` désigne la fermeture réflexive transitive, et `→η` est la règle `[u *] → t` lorsque `u = ↑t`, c'est-à-dire lorsque l'indice 1 n'est pas libre dans u.

Le résultat est la confluence classique de βη (Church-Rosser), dont la preuve ci-dessous suit le schéma standard en tenant compte des constructeurs inertes.

**Conséquences pour red et `≡`.**

- La forme normale d'une expression, si elle existe, est unique.
- `a ≡ c` coïncide avec la βη-convertibilité. C'est donc une relation d'équivalence, en particulier transitive.
- Deux résultats classiques du λ-calcul sont cités sans être redémontrés : l'ordre normal trouve la forme normale β quand elle existe (théorème de standardisation), et un terme a une forme normale βη exactement quand il a une forme normale β (voir Barendregt, *The Lambda Calculus*).

**Plan.** (A) lemmes techniques, (B) β est confluente, (C) η est confluente, (D) β et η commutent, (E) lemme de Hindley-Rosen.

**Constructeurs inertes.** Dans toutes les preuves, `$`, `;` et `=` n'interviennent que comme contextes : un pas de réduction a lieu dans l'un de leurs arguments, jamais sur le nœud lui-même. Le décalage et la substitution les traversent structurellement. Chaque récurrence gagne donc seulement des cas de congruence, traités comme celui de l'application sans rédex à la racine.

### (A) Lemmes techniques

Ces lemmes se démontrent par récurrence structurelle. Ce sont les lemmes usuels du calcul à indices de De Bruijn, que je n'écris pas en détail. Le symbole `→` désigne ici un pas β ou un pas η.

- **A1.** Si `t → t'`, les indices libres de t' sont des indices libres de t. Une réduction ne crée jamais de variable libre.
- **A2.** Si `t → t'`, alors `↑t → ↑t'`. Réciproquement, si `↑t → s`, alors `s = ↑t'` avec `t → t'`.
- **A3.** Si `t → t'`, alors `t{k := u} → t'{k := u}`, par la même règle et en une étape.
- **A4.** Si `u → u'`, alors `t{k := u} ↠ t{k := u'}`, avec autant d'étapes que d'occurrences de l'indice k dans t, par la même règle.
- **A5.** `(↑u){1 := v} = u` pour tout v. De plus `(↑2 u){1 := *} = u`, où `↑2` est le décalage de seuil 2.

### (B) La β-réduction est confluente

C'est la méthode de Tait et Martin-Löf, dans la présentation de Takahashi. On définit la **réduction parallèle** `⇒` :

- `s ⇒ s` pour un symbole, et `n ⇒ n` pour un indice ;
- si `t ⇒ t'` alors `[t] ⇒ [t']` et `$t ⇒ $t'` ;
- si `t ⇒ t'` et `u ⇒ u'` alors `t u ⇒ t' u'`, `t ; u ⇒ t' ; u'` et `t = u ⇒ t' = u'` ;
- si `t ⇒ t'` et `u ⇒ u'` alors `[t] u ⇒ t'{1 := u'}`.

On a `→β ⊆ ⇒ ⊆ ↠β`, donc la fermeture réflexive transitive de `⇒` est `↠β`. Un lemme de substitution (classique, par récurrence sur la dérivation de `t ⇒ t'`, le cas β utilisant la commutation de deux substitutions) donne : si `t ⇒ t'` et `u ⇒ u'`, alors `t{k := u} ⇒ t'{k := u'}`.

Le **développement complet** `t†` d'une expression se définit par :

- `t† = t` pour un symbole ou un indice ;
- `([t])† = [t†]`, `($t)† = $(t†)`, `(t ; u)† = t† ; u†`, `(t = u)† = t† = u†` ;
- `(t u)† = t₀†{1 := u†}` si `t = [t₀]`, et `(t u)† = t† u†` sinon.

**Lemme (triangle).** Si `t ⇒ u`, alors `u ⇒ t†`.

Par récurrence sur la dérivation de `t ⇒ u`. Les cas de congruence se règlent par l'hypothèse de récurrence. Dans le cas de `t = [t₀] v`, il y a deux sous-cas :

1. La dérivation utilise la règle de l'application : `u = [t₀'] v'` avec `t₀ ⇒ t₀'` et `v ⇒ v'`. Par récurrence `t₀' ⇒ t₀†` et `v' ⇒ v†`, et la règle β donne `[t₀'] v' ⇒ t₀†{1 := v†} = t†`.
2. La dérivation utilise la règle β : `u = t₀'{1 := v'}`. Par récurrence `t₀' ⇒ t₀†` et `v' ⇒ v†`, et le lemme de substitution donne `t₀'{1 := v'} ⇒ t₀†{1 := v†} = t†`.

Quand t = t₁ t₂ avec t₁ qui n'est pas une abstraction, on a `u = t₁' t₂'` avec `t₁ ⇒ t₁'` et `t₂ ⇒ t₂'`, et `t₁' ⇒ t₁†`, `t₂' ⇒ t₂†` par récurrence. La règle de l'application donne `u ⇒ t₁† t₂† = t†`, même si `t₁†` est une abstraction, car le développement complet n'a pas réduit ce redex.

**Conclusion (B).** Si `t ⇒ u` et `t ⇒ v`, alors `u ⇒ t†` et `v ⇒ t†` : `⇒` a la propriété du losange. Il en est de même de sa fermeture réflexive transitive `↠β`, qui est donc confluente. ∎

### (C) La η-réduction est confluente

La réduction η termine : chaque pas diminue strictement la taille de l'expression. Elle est aussi localement confluente. Prenons deux redex η d'une même expression :

- S'ils sont disjoints, les deux pas commutent.
- Sinon l'un est dans l'autre. Le redex extérieur est `[u *]` avec `u = ↑t`, et l'autre est dans u, disons `u → u'`. Le corps `u *` est une application, pas une abstraction, donc il ne fournit pas d'autre redex en tête ; si u est lui-même un redex, il est dans u. Par A2, `u' = ↑t'` avec `t → t'`, donc `[u' *]` est encore un redex. Contracter d'abord l'extérieur donne t, contracter d'abord l'intérieur puis l'extérieur donne t', et `t → t'`. Les deux se rejoignent en t'.

Par le lemme de Newman (terminaison et confluence locale), `↠η` est confluente. ∎

### (D) β et η commutent

**Lemme (carré).** Si `t →β v` et `t →η u`, il existe w tel que `v ↠η w` et (`u →β w` ou `u = w`).

Le côté `↠η` est nécessaire : un pas β peut dupliquer un redex η. Par exemple, dans `(λz. z z)(λx. f x)`, le pas β donne `(λx. f x)(λx. f x)`, qui a deux redex η, alors que le pas η donne `(λz. z z) f`, qui se réduit par β en `f f`.

**Démonstration.** Par récurrence sur t, selon l'endroit où se trouvent les deux redex.

1. **Aucun des deux n'est à la racine.** Si les deux sont dans le même sous-terme direct, on conclut par récurrence. Sinon ils sont dans deux sous-termes différents (arguments d'une application, d'un `;` ou d'un `=`) et commutent : on prend pour w le résultat des deux pas.
2. **Le redex η est à la racine** : `t = [e *]` avec `e = ↑s`, donc `u = s`.
   - (a) Le pas β est dans e : `e →β e'`. Par A2, `e' = ↑s'` avec `s →β s'`. Alors `v = [e' *]` est un redex η et `v →η s'`. Comme `u = s →β s'`, on prend `w = s'`.
   - (b) Le pas β est le corps `e *` lui-même : `e = [a]`, et comme `e = ↑s`, on a `s = [a₀]` et `a = ↑2 a₀`. Le pas β donne `v = [a{1 := *}] = [a₀]` par A5, et `u = s = [a₀]`. Donc `v = u`.
3. **Le redex β est à la racine** : `t = [a] b` et `v = a{1 := b}`.
   - (a) Le pas η est dans a : `a →η a'`. Alors `u = [a'] b →β a'{1 := b} =: w`, et `v →η w` par A3.
   - (b) Le pas η est dans b : `b →η b'`. Alors `u = [a] b' →β a{1 := b'} =: w`, et `v ↠η w` par A4.
   - (c) Le pas η est sur la tête `[a]` : `a = e *` avec `e = ↑s`, et le pas η donne `u = s b`. Par ailleurs `v = (e *){1 := b} = e{1 := b} b = s b` par A5. Donc `v = u`. ∎

**Extension aux suites de pas.**

- (i) Si `t →β v` et `t ↠η u`, il existe w tel que `v ↠η w` et (`u →β w` ou `u = w`). Par récurrence sur la longueur de `t ↠η u`. Si elle est nulle, on prend `w = v`. Sinon `t →η u₁ ↠η u`, et le lemme donne `v ↠η w₁` avec `u₁ = w₁` ou `u₁ →β w₁`. Dans le premier cas `v ↠η u₁ ↠η u`, et on prend `w = u`. Dans le second, l'hypothèse de récurrence appliquée à `u₁ →β w₁` et `u₁ ↠η u` donne w avec `w₁ ↠η w` et (`u →β w` ou `u = w`) ; alors `v ↠η w₁ ↠η w`.
- (ii) Si `t ↠β v` et `t ↠η u`, il existe w tel que `v ↠η w` et `u ↠β w`. Par récurrence sur la longueur de `t ↠β v`. Si `t →β v₁ ↠β v`, (i) donne `v₁ ↠η w₁` et `u ↠β w₁` (en au plus un pas). L'hypothèse de récurrence appliquée à `v₁ ↠β v` et `v₁ ↠η w₁` donne w avec `v ↠η w` et `w₁ ↠β w`. Donc `u ↠β w₁ ↠β w`.

### (E) Conclusion : lemme de Hindley-Rosen

Notons R₁ = `↠β` et R₂ = `↠η`. Ce sont deux relations réflexives et transitives. Chacune a la propriété du losange, par (B) et (C). Par (D)(ii), si `t R₁ v` et `t R₂ u`, il existe w avec `v R₂ w` et `u R₁ w`. Donc R₁ ∪ R₂ a la propriété du losange : pour deux images de t par R₁ ∪ R₂, on est dans l'un des cas R₁/R₁ et R₂/R₂ (par (B) et (C)) ou R₁/R₂ et R₂/R₁ (par (D)). Un losange pour une relation entraîne un losange pour sa fermeture transitive (par pavage du diagramme), et `(R₁ ∪ R₂)` a pour fermeture réflexive transitive `↠`. Donc `↠` est confluente. ∎

### Ce qui est démontré et ce qui est cité

- Le schéma complet de la preuve de confluence est donné, avec les cas de commutation β/η détaillés.
- Les lemmes techniques A2 à A5 et le lemme de substitution pour `⇒` sont énoncés mais non redémontrés : ce sont des récurrences structurelles routinières sur les indices de De Bruijn.
- Sont cités : le théorème de standardisation, l'équivalence « forme normale βη si et seulement si forme normale β », le lemme de Newman, et la solidité usuelle de la logique équationnelle.

## Encodage d'un monoïde

Un monoïde est un ensemble muni d'une opération binaire associative et d'un élément neutre. Comme la logique démonstrative est non typée, on encode l'opération par un symbole `m`, utilisé sous forme curryfiée (`m x y`), et le neutre par un symbole `e`. Les lois sont posées comme axiomes.

### 1. Axiomes

| Loi | Énoncé | Notation nommée | Indices de De Bruijn |
| --- | --- | --- | --- |
| Neutre à gauche | pour tout x, `m e x = x` | `^x (m e x = x)` | `[ m e * = * ]` |
| Neutre à droite | pour tout x, `m x e = x` | `^x (m x e = x)` | `[ m * e = * ]` |
| Associativité | pour tous x, y, z, `m (m x y) z = m x (m y z)` | `^x ^y ^z (m (m x y) z = m x (m y z))` | `[[[ m (m ''* '*) * = m ''* (m '* *) ]]]` |

Dans `[[[ ... ]]]`, l'indice `*` est le dernier argument (z), `'*` le deuxième (y) et `''*` le premier (x). On donne un nom à chaque axiome avec la notation `&` :

```
& lid   ([ m e * = * ])
& rid   ([ m * e = * ])
& assoc ([[[ m (m ''* '*) * = m ''* (m '* *) ]]])
```

Je traite `& nom démonstration` comme une abréviation : le nom est remplacé par la démonstration avant tout calcul, donc `Ax` compte bien les axiomes développés. Avec la notation `^x`, l'abstraction entoure l'axiome : `^x (m e x = x)` se lit « pour tout x, m e x = x », et sa conclusion est (`[m e *]`, `[*]`). Grâce à l'η-réduction, `[m e *]` est équivalent à `m e` : l'axiome `lid` entraîne `m e = [*]` (par la règle ξ, puis η). Ce n'est pas le cas de `rid` ni de `assoc`.

### 2. Instancier un axiome

Un axiome universel est une égalité entre deux abstractions ; on l'instancie par application, puis `$` réduit les deux côtés. Les parenthèses sont nécessaires parce que `$` a la plus forte précédence.

| Démonstration | Conclusion |
| --- | --- |
| `$(lid t)` | `m e t = t` |
| `$(rid t)` | `m t e = t` |
| `$(assoc a b c)` | `m (m a b) c = m a (m b c)` |

Par exemple, la conclusion de `lid t` est (`[m e *] t`, `[*] t`), et `$` la réduit en (`m e t`, `t`).

### 3. Un premier théorème : unicité du neutre

Si un second symbole `e2` est neutre à droite, alors `e = e2`. On pose l'axiome :

```
& rid2 ([ m * e2 = * ])
```

La démonstration est `$(rid2 e) ; $(lid e2)`. Calcul des conclusions :

| Expression | left | right |
| --- | --- | --- |
| `$(rid2 e)` | `m e e2` | `e` |
| `$(lid e2)` | `m e e2` | `e2` |
| `$(rid2 e) ; $(lid e2)` | `e` | `e2` |

Pour `;`, le cas 1 s'applique, car les deux côtés gauches `m e e2` sont identiques : la conclusion est (`e`, `e2`). Les axiomes utilisés sont `lid` et `rid2`, et le théorème de solidité donne `e =_{lid, rid2} e2`.

### 4. Une démonstration en chaîne

Avec un symbole `k`, la démonstration `$(lid (m e k)) ; $(lid k)` démontre `m e (m e k) = k`. Ici les conclusions sont (`m e (m e k)`, `m e k`) et (`m e k`, `k`). Le cas 1 ne s'applique pas, mais le cas 2 oui (le membre droit du premier égale le membre gauche du second), et la conclusion est (`m e (m e k)`, `k`).

### 5. Points d'attention

1. **Pas de sorte.** Les quantificateurs portent sur tous les termes. L'axiome `lid` vaut donc aussi pour `m`, `e` ou `[*]` : `$(lid m)` démontre `m e m = m`. On obtient la théorie équationnelle des monoïdes sur l'univers entier des termes, pas sur une sorte M. Restreindre à une sorte demanderait des axiomes conditionnels, que le formalisme ne fournit pas directement.
2. **Cohérence.** Grâce à l'η-réduction, les trois axiomes sont satisfaits dans le λ-calcul βη pur par `m = [[[ ''* ('* *) ]]]` (la composition, c'est-à-dire le combinateur B) et `e = [*]` (l'identité). Par exemple `m e t` se réduit en `[t *]`, puis en `t` par η. Si les axiomes permettaient de démontrer l'égalité de deux symboles distincts autres que `m` et `e`, cette égalité serait valide dans le λ-calcul βη après substitution de B et I à `m` et `e`, ce qui est faux par Church-Rosser. La théorie n'est donc pas triviale.
3. **Version concrète sans axiome.** Si l'on définit `& m [[[ ''* ('* *) ]]]` et `& e [*]` comme des termes, les lois deviennent des théorèmes. Par exemple, pour un symbole `t`, la démonstration `(m e t) ; t` démontre `m e t = t`, par le cas 1 de `;` : `m e t` et `t` ont pour forme normale `t`. Sans l'η-réduction, ni cette preuve ni l'axiome de neutre ne seraient valides.

### 6. Points à confirmer

- Le texte d'origine ne précise pas la portée de `^x` : je l'ai toujours parenthésée.
- `& nom démonstration` est traité comme une abréviation et non comme l'introduction d'un symbole.

## Logique classique

Cette section part de votre convention (vraie = égale à `[*]`, implication = application, modus ponens par β) et la complète en donnant une valeur au faux. Les calculs ont été vérifiés avec un petit évaluateur de termes à indices de De Bruijn (βη, ordre normal).

### 1. Deux valeurs de vérité

- ⊤ = `[*]`, l'identité, conformément à votre convention.
- ⊥ = `[[*]]`, la fonction constante qui renvoie ⊤ (c'est `K I`).

Pour tout terme q, `⊤ q` se réduit en `q` et `⊥ q` se réduit en `⊤`. L'application `p q` se comporte donc exactement comme l'implication classique sur {⊤, ⊥} :

| p | q | `p q` |
| --- | --- | --- |
| ⊤ | ⊤ | ⊤ |
| ⊤ | ⊥ | ⊥ |
| ⊥ | ⊤ | ⊤ |
| ⊥ | ⊥ | ⊤ |

### 2. Connecteurs dérivés

Les autres connecteurs se définissent à partir de l'implication et de ⊥ :

| Connecteur | Définition | Terme clos |
| --- | --- | --- |
| ¬p | `p ⊥` | `& neg [ * [[*]] ]` |
| p ∨ q | `(p ⊥) q`, soit ¬p ⇒ q | `& or [[ ('* [[*]]) * ]]` |
| p ∧ q | `(p (q ⊥)) ⊥`, soit ¬(p ⇒ ¬q) | `& and [[ ('* (* [[*]])) [[*]] ]]` |

On pose aussi `& top [*]` et `& bot [[*]]`. Ce sont des termes clos, sans aucun axiome. Leurs valeurs sur {⊤, ⊥} sont les valeurs classiques, et restent des formes normales ⊤ ou ⊥ :

| p | q | ¬p | p ∨ q | p ∧ q |
| --- | --- | --- | --- | --- |
| ⊤ | ⊤ | ⊥ | ⊤ | ⊤ |
| ⊤ | ⊥ | ⊥ | ⊤ | ⊥ |
| ⊥ | ⊤ | ⊤ | ⊤ | ⊥ |
| ⊥ | ⊥ | ⊤ | ⊥ | ⊥ |

### 3. Les tautologies se démontrent par calcul

Prenons le tiers exclu `p ∨ ¬p`, avec une paire de Church pour regrouper les deux cas :

```
& lem  [ or * (neg *) ]
& pair [[[ * ''* '* ]]]
```

| Démonstration | Conclusion | Pourquoi |
| --- | --- | --- |
| `(lem top) ; top` | `lem top = top` | cas 1 de `;` : `lem top` se réduit en `[*]` |
| `(lem bot) ; top` | `lem bot = top` | cas 1 de `;` : `lem bot` se réduit en `[*]` |
| `(pair (lem top) (lem bot)) ; (pair top top)` | `pair (lem top) (lem bot) = pair top top` | les deux côtés ont pour forme normale `[ * [*] [*] ]` |

La dernière équation est une seule équation qui dit « vrai pour toutes les valeurs de p ». Pour n atomes, on utilise un n-uplet de Church à 2^n composantes.

La loi de Peirce `((p ⇒ q) ⇒ p) ⇒ p`, qui s'écrit `((p q) p) p`, n'est pas intuitionniste. Elle se démontre de la même façon, car elle vaut ⊤ pour les quatre valeurs de (p, q) :

| p | q | `((p q) p) p` |
| --- | --- | --- |
| ⊤ | ⊤ | ⊤ |
| ⊤ | ⊥ | ⊤ |
| ⊥ | ⊤ | ⊤ |
| ⊥ | ⊥ | ⊤ |

Une formule qui n'est pas une tautologie ne se démontre pas. Pour la formule `p` seule, `pair ⊤ ⊥` et `pair ⊤ ⊤` ont des formes normales distinctes.

**Théorème.** Une formule propositionnelle φ à n atomes, construite avec `⇒`, `⊥` et les connecteurs dérivés, est une tautologie classique si et seulement si l'équation « le n-uplet de ses 2^n valeurs » = « le n-uplet de ⊤ » est démontrable sans axiome.

*Preuve.* Si φ est une tautologie, les deux n-uplets ont la même forme normale, et `;` conclut par le cas 1. Réciproquement, sans axiome, d'après la solidité une équation démontrable relie deux termes βη-convertibles. Par confluence, ils ont alors la même forme normale (elles existent ici), donc chaque composante vaut ⊤. ∎

### 4. Raisonner à partir d'hypothèses

Soient P et Q deux symboles, et deux hypothèses posées comme axiomes :

```
& ax1 (P = top)
& ax2 (P Q = top)
```

Le modus ponens est alors une démonstration : `$(ax1 Q) ; ax2` démontre `Q = top`.

| Expression | left | right |
| --- | --- | --- |
| `ax1 Q` | `P Q` | `top Q` |
| `$(ax1 Q)` | `P Q` | `Q` |
| `ax2` | `P Q` | `top` |
| `$(ax1 Q) ; ax2` | `Q` | `top` |

Le cas 1 de `;` s'applique, car les deux membres gauches valent `P Q`. Les axiomes utilisés sont `ax1` et `ax2`. Les hypothèses sont globales, et c'est la seule forme d'hypothèse du formalisme : il n'y a pas de théorème de déduction, ce qui évite aussi le paradoxe de Curry.

### 5. Pourquoi pas d'axiomes logiques universels

Les lois logiques valent sur {⊤, ⊥}, mais pas sur l'univers entier des termes. Si on les pose comme axiomes quantifiés sur tous les termes, la théorie devient triviale. Deux exemples, dont les réductions ont été vérifiées :

1. **Axiome K universel** : `[[ '* (* '*) = top ]]`, c'est-à-dire `^p ^q (p (q p) = top)`. On instancie p par `K = [[ '* ]]` et q par `[a]`, avec a un symbole. Alors `p (q p)` se réduit en `[a]`, donc `[a] = [*]`. En appliquant les deux côtés à un terme b, on obtient `a = b` pour tous a et b.
2. **Tiers exclu universel** : `[ (* bot) (* bot) = top ]`, c'est-à-dire `^p ((p ⊥)(p ⊥) = top)`. On instancie p par `[K]`, la fonction constante K. Alors `(p ⊥)(p ⊥)` se réduit en `K K`, donc `K K = [*]`. En appliquant à y, on obtient `K = y` pour tout y.

C'est le même phénomène que le paradoxe de Curry : en l'absence de types, un quantificateur universel parcourt aussi les termes qui ne se comportent pas comme des propositions. Une logique classique ne peut donc pas se définir par des axiomes logiques quantifiés sur tout l'univers. Le schéma reste au niveau du méta-langage : on écrit les axiomes pour des atomes précis, comme `ax1` et `ax2` ci-dessus.

### 6. Pour aller au-delà du propositionnel

- **(A) Sortes ou équations conditionnelles.** Ajouter au formalisme un moyen de restreindre un quantificateur à une sorte « proposition ». Cela rejoint l'idée d'un fragment typé ou d'axiomes conditionnels.
- **(B) Plongement profond.** Représenter formules et preuves comme des données, avec un vérificateur `check` écrit comme un λ-terme : « φ est démontrable » devient `check d = top`, calculé par `;`. On obtient toute la logique du premier ordre, mais c'est une logique décrite dans le formalisme et non pas utilisée directement par lui.
- **(C) Quantificateurs par calcul.** La quantification universelle externe existe déjà (`^x a = ^x b`), mais seulement en position positive, au sommet d'un énoncé. Un quantificateur imbriqué comme terme n'est pas λ-définissable : par le théorème de Scott, l'ensemble des f tels que `f x = ⊤` pour tout x est non trivial et clos par conversion, donc non décidable. On peut en revanche quantifier sur un domaine fini par énumération.

## Voie A : sortes et équations conditionnelles

### Pourquoi la logique propositionnelle ne suffit plus

Les axiomes universels sur tout l'univers non typé effondrent la théorie (K, tiers exclu : phénomène de Curry/Russell). Il faut donc des axiomes **gardés** : « pour tout `x` *de sorte S*, `l = r` ». Les gardes « totales » (rétractions, fonction `S x` qui vaut `x` ou diverge) sont rejetées : par point fixe de la négation, on retombe sur l'effondrement (cf. Scott). Solution retenue : des **équations conditionnelles de Horn**, où la sorte est un prédicat `isS t = ⊤` dont l'appartenance se **démontre** comme n'importe quelle égalité.

### Nouvelle forme de conclusion

Une démonstration conclut soit une équation `l = r` (comme avant), soit une **règle** `{p₁ = q₁, …, pₙ = qₙ} ⇒ l = r`. Trois constructeurs inertes s'ajoutent :

- **R1, axiome de Horn** : `H => a = b` (écrit par exemple `isM * = top => m e * = *`). Conclusion : la règle `(H ; a ; b)`. L'index `*` y est libre : la règle est universelle en `*`.
- **R2, instanciation** : `x @ t`, où `x` conclut une règle. Substitue `t` à l'indice 1 dans `H`, `a`, `b` (par β). C'est la lecture « pour tout » de `^`.
- **R3, décharge** : `x # y`, où `x` conclut une règle `((p,q) :: reste ⇒ l = r)` et `y` conclut `c = d` avec `p ≡ c` et `q ≡ d`. Conclusion : `reste ⇒ l = r`, ou `l = r` si `reste` est vide.

Les anciens constructeurs (`;`, `$`, `=`) sont **bloqués** sur une règle non déchargée : `x ; y` retombe sur le cas « `x ; y` se démontre lui-même ». Une règle non déchargée ne s'emploie donc jamais comme une égalité.

### Solidité

`=_A` est maintenant la plus petite congruence βη stable par substitution et **fermée par les règles de Horn** de `A`. Théorème : si `concl(x)` est définie, c'est une conséquence de `Ax(x)` (au sens Horn). Preuve par récurrence structurelle : R1 est un axiome ; R2 est la stabilité par substitution ; R3 est la coupure (modus ponens) ; le reste est inchangé. La confluence βη n'est toujours pas utilisée.

### Exemple : un monoïde à sorte

Sorte `isM`. Axiomes (écrits en notation du prototype) :

- `sE : isM e = top`  (e est de sorte M)
- `lid : isM * = top => m e * = *`
- `rid2 : isM * = top => m * e2 = *`

Alors `(rid2@e # sE) ; (lid@e2 # sE2)` conclut `e = e2` (unicité du neutre). Le prototype le confirme : `rid2@e # sE` donne `m e e2 = e`, `lid@e2 # sE2` donne `m e e2 = e2`, et `;` conclut `e = e2`.

En revanche `lid @ m # sE` est **bloquée** : on ne peut pas décharger `isM m = top`, qui n'a pas de preuve. La loi ne s'applique que là où la sorte est démontrée.

### Exemple : la sorte Bool, sans effondrement

On pose `isBool t = top` comme sorte, avec les axiomes `sT : isBool top = top`, `sF : isBool bot = top`, `sApp` (si `p` et `q` sont booléens, `p q` l'est), `sP` pour les atomes, puis K et le tiers exclu **gardés** par `isBool`.

Résultats du prototype :

- `K@top@bot # sT # sF` conclut `top (bot top) = top`, qui se réduit à `top = top` : K est utilisable sur des booléens.
- `K@K@[a]` reste une règle non déchargée : `isBool K = top` n'a **aucune** preuve (on ne peut pas décharger avec `sT` ni `sF`), donc l'instance d'effondrement `K a → [a]` est inaccessible. Les trois décharges tentées donnent « bloquée ».
- Tiers exclu : `EM @ P # sP` conclut `P bot (P bot) = top` pour un atome `P` de sorte Bool ; mais `EM @ K # sT` est bloqué.

### Cohérence (esquisse)

Les termes booléens clos s'évaluent en `top` ou `bot` ; en interprétant les atomes par `top`, tous les axiomes gardés sont vrais dans ce modèle, tandis que `top = bot` ne l'est pas. La théorie gardée est donc non triviale. Une preuve complète (sorte `isM` incluse) reste à écrire.

### Points ouverts

- Conclusions séquents `(H ; l ; r)` vs principe « une unique paire (left, right) » : les règles sont une forme de conclusion supplémentaire.
- Notation ASCII de `=>`, `@`, `#`, et leur précédence.
- Ordre de décharge des hypothèses (actuellement : la première de la liste).
- Sucre éventuel `^x:S` pour `^x (isS x = top => …)`.
- Règles sous abstraction (`^x` autour d'une règle) : à définir.

Vérifié par un prototype Python (évaluateur De Bruijn βη + calcul des conclusions).

## Voie D : cadre logique (méta-implication)

Cette voie a été proposée par l'auteur. Elle est voisine de la voie A mais n'ajoute aucun constructeur au noyau.

### Idée

- Les **formules** sont des données : des termes construits avec des symboles (`imp`, `bot`, `prop`, `p1`, `p2`, …).
- `φ = I` (avec `I` = `[*]`) se lit « φ est démontrable », c'est-à-dire « ⊢ φ ».
- L'**application** est la **méta-implication** ⊢ : `p q = I` se lit « de `p` on déduit `q` ». La décharge est gratuite, car `I x` se réduit en `x`.
- `^` se lit « pour tout » du méta-niveau (comme `⋀` dans Isabelle/Pure).
- `prop p = I` signifie que `p` est une formule bien formée. C'est la garde, à la place du prédicat `isS` de la voie A.
- La logique objet est choisie en écrivant ses axiomes. Le bot est un **symbole**, pas `[[*]]`.

### Un système classique complet (propositionnel)

```
& I [*].
& prop1 (prop p1 = I).
& prop2 (prop p2 = I).
& prop3 (prop p3 = I).
& PBOT (prop bot = I).
& PIMP ^p ^q (prop p (prop q (prop (imp p q))) = I).
& MP  ^p ^q (prop p (prop q (imp p q (p q))) = I).
& AK  ^p ^q (prop p (prop q (imp p (imp q p))) = I).
& AS  ^p ^q ^r (prop p (prop q (prop r
         (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))))) = I).
& RPA ^p (prop p (imp (imp (imp p bot) bot) p) = I).
```

Par rapport à la première proposition, trois corrections :

- **AS corrigé.** La forme `imp (imp p (imp q r)) (imp (imp p r) (imp q r))` n'est pas une tautologie (contre-exemple : p = ⊥, q = ⊤, r = ⊥). Une recherche bornée par clôture sous MP, sur 38 formules (profondeur 2), dérive `bot` avec cette forme et ne le dérive pas avec la forme corrigée. C'est un contrôle empirique, pas une preuve de cohérence.
- **`PBOT`** : `bot` doit être déclaré bien formé.
- **`PIMP`** : la formation des implications doit être écrite.

### Mécanique d'une dérivation

Trois gestes suffisent, tous avec les constructeurs existants (`=`, application, `$`, `;`) :

- **Instancier** un axiome : l'appliquer à des formules `a b`, puis `$` (réduction β).
- **Décharger une garde** : avec `g : prop a = I`, `$ (g Y)` conclut `prop a Y = Y`. Combiné par `;` à l'instance `prop a Y = I`, on obtient `Y = I`.
- **Modus ponens** : de `pab : imp a b = I` et `pa : a = I`, on conclut `b = I` en appliquant `pab` à `(a b)`, puis `pa` à `b`, et en enchaînant avec l'axiome MP par `;`.

Vérifié au prototype : la démonstration de `imp p1 p1 = I` suit le schéma classique en cinq pas (S, K, MP, K, MP), avec toutes les gardes déchargées par `prop1` et `PIMP`. Chaque pas est conclu par le calcul de `concl` du noyau original. Pour retourner une conclusion `I = φ` en `φ = I`, on enchaîne avec le terme `I` par `;`.

### Comparaison avec les autres voies

|  | A | B | C | D |
| --- | --- | --- | --- | --- |
| Formules | termes | données codées | termes | **données (symboles)** |
| Démonstrabilité | règles de Horn | fonction `Check` | calcul | **égalité native `φ = I`** |
| Garde | `isS x = top =>` | dans `Check` | aucune | **`prop p` en tête de terme** |
| Nouveaux constructeurs | `=>`, `@`, `#` | non | non | **non** |
| Quantificateurs objet | gardes | dans `Check` | bornés/Σ1 | **à la HOAS** (`all (^x φ)`) |

D est donc un cadre logique de type LF/Isabelle Pure : formules profondes, démonstrabilité superficielle, gardes par tête de terme.

### Risques et points ouverts

- **Axiomes inconditionnels.** `prop p X = I` vaut pour tout terme `p`, même mal formé, alors qu'une règle de Horn ne s'applique que si `prop p = I` est prouvé. La théorie D est donc plus forte que la voie A ; la cohérence ne se déduit pas de la preuve de solidité de A.
- **Curry.** Pour `p = Y (^p imp p bot)`, le raisonnement de Curry exige `prop p = I`, qui exige elle-même `prop p = I`. Les gardes bloquent donc le paradoxe, à condition de ne **jamais** poser d'axiome `prop` sur des termes arbitraires. C'est un argument informel.
- **Axiomes non linéaires** (`p` apparaît plusieurs fois) : pas de preuve de cohérence immédiate par confluence. Un modèle, ou une traduction vers la voie A, reste à trouver.
- **Quantificateurs** : `all (^x φ)` avec des axiomes de formation et d'instanciation (`all P` conclut `P t`), garde `prop` ; à développer.

Calculs vérifiés par un prototype Python (réutilisation du noyau et de `concl`).

### Cohérence de D : premiers résultats

**But.** Montrer que la théorie `=_A` engendrée par les axiomes de D ne trivialise pas, par exemple que `bot` et `I` ne sont pas égaux.

**Résultat négatif.** D, avec les axiomes inconditionnels `prop t X = I`, n'a aucun modèle non trivial où l'application est monotone, où le plus petit élément `⊥` vérifie `⊥ x = ⊥`, et où `I` est comparé à `⊥` (c'est le cas de D∞, P(ω) et des arbres de Böhm). Preuve :

- `prop (imp p1 p1) = I` et `imp p1 p1 = I` sont des théorèmes de D, donc `prop I = I`.
- Comme `⊥ ⊑ I` et que l'application est monotone, `prop ⊥ ⊑ prop I = I`.
- L'axiome MP instancié en `t = q = ⊥` donne `(prop ⊥)(X) = I` avec `X = (prop ⊥) Y` et `Y = imp ⊥ ⊥ ⊥`.
- Alors `I = (prop ⊥) X ⊑ I X = X = (prop ⊥) Y ⊑ I Y = Y = imp ⊥ ⊥ ⊥`.
- Par monotonie de `imp`, `I ⊑ imp a b c` pour tous `a b c`. Avec `a = b = p1` (donc `imp p1 p1 = I`), on obtient `I ⊑ c` pour tout `c`, donc `I = ⊥` et le modèle est trivial.

Cause : l'axiome est affirmé aussi pour des termes non bien formés comme `⊥` (ou `Ω`), où la garde devrait être inerte. Cela ne prouve pas que D est incohérent (un modèle syntaxique non monotone reste possible), mais élimine les modèles usuels.

**Réparation D⁺ : gardes strictes.** Chaque axiome est écrit avec la garde des deux côtés, et le membre de droite remplace la formule par `I` :

```
& MP ^p ^q (prop p (prop q (imp p q (p q) = I))).
& AK ^p ^q (prop p (prop q (imp p (imp q p) = I))).
```

Remarque de l'auteur : a (b = c) démontre a b = a c (a démontre a = a, et l'application est composante par composante), donc prop p (prop q X) = prop p (prop q I) s'écrit prop p (prop q (X = I)), ce qui donne les deux axiomes ci-dessus. Même principe pour `PIMP`, `AS` (trois gardes) et `RPA`. Pour `p` et `q` bien formés, `prop p = I` donne `prop q X = prop q I`, puis `X = I` : on retrouve les mêmes théorèmes. Pour un terme non bien formé, l'instance n'affirme plus qu'une égalité entre deux termes bloqués, qui est vraie si `prop t` est strict (`⊥`). L'obstruction monotone disparaît.

**Vérifié au prototype.** La dérivation de `imp p1 p1 = I` (S, K, MP, K, MP) passe avec D⁺, avec la même mécanique : pour décharger une garde `g : prop t = I`, on enchaîne `$ (g Y)`, l'axiome, puis `$ (g W)`. L'instance de AK en un terme non bien formé reste en tête de terme : `prop K (prop [a] (…)) = prop K (prop [a] I)`.

**Constat utile.** De `imp a (imp b a) = I` (K) et de MP, on déduit `a (imp b a) = I` pour tout `a` bien formé : un atome ou `bot` se comporte comme une fonction qui renvoie `I` sur les formules qu'il permet de déduire. Un modèle doit donc interpréter les atomes comme des éléments qui s'appliquent, pas comme de simples constantes libres.

**Statut.** La cohérence de D⁺ n'est pas démontrée. Deux pistes : un modèle (atomes interprétés par des valeurs de vérité, `imp` par l'application, `prop` strict ; reste à montrer que `prop` est représentable), ou un argument syntactique (système de réécriture orthogonal).

## Suites possibles

- Rédiger en détail les lemmes techniques A2 à A5 (indices de De Bruijn).
- Voie A explorée (sortes et équations conditionnelles), voie D esquissée (cadre logique). Restent : voie B (plongement profond), voie C (quantificateurs par calcul), la cohérence de D, et les points ouverts des sections « Voie A » et « Voie D ».
