# Logique démonstrative : notions de référence

Nov 28, 2026 · @Jacques

## Présentation initiale

**Portée.** La logique démonstrative proprement dite se limite au mécanisme de base : les fonctions `red`, `left` et `right`, avec `;`, `$`, `=` et `^`. C'est un méta-formalisme, qui permet de représenter différents formalismes en introduisant les axiomes adéquats. Tout ce qui est développé plus loin (monoïde, logique classique propositionnelle D⁺ᵀ avec sa cohérence et sa complétude, éventuels quantificateurs) n'en fait pas partie : ce sont des exemples d'usage, à appeler par exemple « logique classique formalisée en logique démonstrative ».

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

- Décidé : précédence décroissante `$`, puis `=`, puis `;`. Confirmé par l'auteur : `$ a = b` équivaut à `($ a) = b` ; plusieurs `;` consécutifs se traitent de gauche à droite (`a ; b ; c` équivaut à `(a ; b) ; c`) ; `& nom expression` définit nom comme abréviation de expression ; `^x` porte sur l'expression qui suit immédiatement (`^x a b` équivaut à `(^x a) b`, donc `^a ^b (e)` demande des parenthèses autour de e).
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

*Mise à jour. Les risques listés ci-dessous (standardisation avec la règle E, preuve de Howe, extensionnalité et équations ouvertes) concernaient l'approche syntaxique, remplacée par la preuve par modèle de Scott ; le lien avec la version d'origine sans `thm` est mis de côté. Le cas D₀ = T de la construction de D∞ (cpo pointé non treillis) est couvert : la construction de Scott vaut pour tout cpo pointé (notes CS611 de Cornell ; arXiv 1906.05729 avec D₀ = N⁺ ; arXiv 2301.12405, th. 5.1.16). Le §5 est vérifié contre les règles exactes du système : cinq clauses, trois tests de \`;\` et \`$\`, puis cinq tests sur ≡ (η reconnue, pas d'identification de g et k g, redex β caché, cas a≡c et b≡c, \`$\`) donnent chez l'auteur les conclusions prévues ; ≡ est donc contenue dans la convertibilité βη, seule hypothèse dont dépend la solidité.*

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

### Cohérence de D⁺ : argument syntaxique (esquisse)

*Section remplacée : la cohérence de D⁺ᵀ est désormais établie par la section « Cohérence de D⁺ᵀ : preuve par modèle ». Conservée comme trace de l'exploration.*

**Principe.** On montre qu'un système de réécriture `R` est confluent et que chaque instance d'axiome a ses deux membres joignables dans `R`. Alors `=_A` est contenue dans la convertibilité de `R`, et tout couple de formes normales distinctes est non égal.

**Pourquoi reformuler D⁺.** Dans la version de l'auteur, un théorème `φ` est identifié à `I`, donc les formules ne sont plus des données rigides (`I` est lui-même un théorème, `prop I = I`, `a (imp b a) = I`, …). Une réécriture syntaxique y exige des règles sur des termes de jugement mélangés. On adopte donc une variante D⁺ᵀ à la manière de Isabelle/Pure : un symbole `thm` pour « est démontrable ». Les formules restent des données rigides, `thm φ = I` exprime ⊢ φ, et `prop φ = I` exprime « φ est bien formée ». Les axiomes gardent la forme `garde (garde (… (équation)))`, avec la remarque de l'auteur sur `a (b = c)` :

```
& PIMP ^a ^b (prop a (prop b (prop (imp a b) = I))).
& K    ^a ^b (prop a (prop b (thm (imp a (imp b a)) = I))).
& MP   ^a ^b (prop a (prop b (thm (imp a b) (thm a (thm b = I))))).
```

(et de même pour S et RPA ; `prop p1 = I`, `prop bot = I` pour les atomes). MP est une clause de Horn : les hypothèses `thm (imp a b)` et `thm a` sont des têtes de termes rigides, appliquées à l'équation `thm b = I`.

**Le système `R`** (règles closes, sur des formules `a`, `b` bien formées construites avec les atomes, `bot` et `imp`) :

- β et η (qui incluent `I x → x`, puisque `I` = `[*]`).
- **P** : `prop φ → I`.
- **T** : `thm φ → I` si `φ` est dérivable (c'est-à-dire une tautologie classique, par complétude du système de Hilbert).
- **H** : `thm a (thm b) → thm a I` si `imp a b` est dérivable (hypothèse ⊢ conclusion).
- **MP** : `thm (imp a b) (thm a (thm b)) → thm (imp a b) (thm a I)`.
- **E** (termes mal formés) : `prop t Z → prop t ◦` si `t` n'est convertible à aucune formule bien formée. Elle rend vraies les instances d'axiomes en un tel terme (y compris `I` lui-même), qui deviennent deux fois `prop t ◦`.

**Ce qui est vrai de `R`, vérifié au prototype** sur un fragment borné (2 atomes, formules de profondeur ≤ 2, 7 termes mal formés, dont I lui-même) :

- Aucune des 1 264 paires de termes de test pour les chevauchements T/H/MP/E n'est non confluente (toutes les formes normales sont uniques).
- Chacune des 1 826 instances d'axiomes (MP, K, S, PIMP, RPA, en termes bien ou mal formés) a ses deux membres de même forme normale.
- `thm bot` est une forme normale, distincte de `I` : pas d'effondrement. `thm (p1 → p1)` se réduit à `I`.

Les paires critiques se ramènent toutes à des faits propositionnels : si `a` est dérivable, alors `imp (imp a b) b` l'est ; si `imp a b` et `a` le sont, `b` l'est, etc. Ces faits sont des tables de vérité.

**Ce qui reste à établir pour une preuve complète :**

- une analyse des cas générale des paires critiques (esquisse ci-dessus, à écrire) ;
- la confluence de `R` avec le λ-calcul βη : théorème de Müller (1992) pour β + réécriture algébrique linéaire à gauche confluente ; à vérifier pour η, avec des symboles d'arités mixtes (`thm` appliqué à 1 puis 2 arguments) et la condition de classe de `E` ;
- le lien avec le système de l'auteur (identification `φ = I`), qui n'est pas couvert par cet argument.

Tout ceci reste une esquisse empirique, pas une preuve.

### D⁺ : η, arités et le vrai obstacle

*Section remplacée (voir la preuve par modèle). Conservée comme trace de l'exploration.*

**Correction.** La première version de `E` exceptait `I`. Une instance d'axiome en `t = I` n'était alors pas joignable. Avec `E` sur tout terme non convertible à une formule, les 1 826 instances testées sont joignables.

**Arités : pas un obstacle.** Les règles de `R` (P, T, H, MP) sont closes, sans variable ni λ, et chacune réduit la taille du terme : `R` termine. La confluence locale se réduit à une analyse finie de paires critiques (T/H, T/MP, H/MP, H/H, `E` contre les autres, `E` ne chevauchant jamais P puisque sa garde exclut les formules). Par Newman, `R` est confluent, que `thm` soit appliqué à un ou à deux arguments : les termes sont des arbres binaires d'application. Aucun théorème de curryfication (Kahrs, Kennaway et al.) ni de Müller n'est nécessaire.

**η : pas un obstacle.** On applique le lemme de Hindley-Rosen : βη est confluent (section confluence), `R` est confluent, et les deux commutent. Les membres gauches de `R` sont clos et sans λ : aucun redex β ou η ne peut se trouver dans un redex de `R`, ni les chevaucher. La β-réduction copie ou efface des redex de `R` sans les modifier (ils sont clos) ; η n'en crée ni n'en détruit. Le lemme de bande (si M →\_R M' et M →\_β M'', alors M'' →\*\_R N et M' →\_β N) suit par analyse des positions. Pour `E`, la condition porte sur la classe de convertibilité de `t` définie avec `R` sans `E` (R0), et `E` ne change aucune classe : un terme `prop t Z` avec `t` mal formé reste bloqué.

**Le vrai obstacle : l'extensionnalité.** Un axiome `^p ^q (…)` affirme l'égalité de deux **abstractions**, donc, en l'appliquant à des variables, une équation **ouverte** `L(x, y) = R'(x, y)`. Or `R` ne prouve que les instances closes :

- Si on oriente l'égalité des abstractions en règle `A → B`, la paire critique avec β sur `A y` (y variable) donne deux termes bloqués distincts : non joignable.
- Si on oriente l'équation ouverte en règle avec variables, elle est non linéaire (`x` y apparaît trois fois), et sa β-instanciation par des termes non variables peut casser la confluence (type Klop).

**Ce qui est donc établi (au lemme de paires critiques près) :** la cohérence de la **théorie des instances closes** de D⁺ᵀ (βη, congruence, et toutes les instances closes des axiomes), pas celle de la théorie complète, qui contient les équations ouvertes. La différence se voit dès qu'on raisonne **sous un `^`** avec une formule variable (par exemple une preuve interne du théorème de la déduction).

**Piste pour la théorie complète.** Passer à la fermeture extensionnelle (règle ω) de la convertibilité de `R` sur les termes clos, par la bisimilarité applicative : la plus grande relation `~` telle que `M ~ N` entraîne `M P ~ N P` pour tout `P` clos, et que deux termes de tête `prop` avec premier argument mal formé soient identifiés. Il faut montrer que `~` est une congruence (méthode de Howe), que les axiomes y sont valides (leurs instances closes sont jointes) et que `I` et `thm bot` y restent distincts. Le point risqué est la règle `E`, qui n'est pas monotone.

## Cohérence de D⁺ : bisimilarité applicative (esquisse)

*Section remplacée (voir la preuve par modèle). Conservée comme trace de l'exploration.*

But : combler l'écart « extensionnalité / ω » laissé par l'argument syntaxique, qui ne montre la cohérence que des instances closes. On construit un modèle observationnel : la théorie de D⁺ᵀ est incluse dans une équivalence ≈ qui sépare `I` de `thm bot`.

### Définitions

- Termes clos : λ-termes sans variable libre, avec les symboles constants (imp, bot, prop, thm, p1..p3, I, ...) et les constructeurs inertes `\$ ; =`.
- Évaluation de tête faible ⇓ : on réduit par β, η, `I x → x` et les règles R (P, T, H, MP, E). Observables : une abstraction `λx.A`, ou une tête constante bloquée `c M₁ ... Mₙ`.
- Bisimilarité extensionnelle \~ : la plus grande relation symétrique S sur les termes clos telle que M S N entraîne (E1) pour tout P clos, `M P` S `N P` ; (E2) si M ⇓ `c M⃗`, alors N ⇓ `c N⃗` avec Mᵢ S Nᵢ pour tout i (et symétriquement).
- Les règles ξ et ω sont incluses par construction : (E1) quantifie sur tous les arguments clos. Deux abstractions égales sur toutes les instances closes sont donc \~, ce qui est exactement ce que demandent les axiomes ouverts `L(x,y) = R'(x,y)`.
- Sur les termes ouverts : M ≈ N si Mσ \~ Nσ pour toute substitution close σ.

### Lemmes

- **L1 (réduction ⊆ \~).** Si M → N par β, η, `I x → x` ou R, alors M \~ N. Demande confluence et standardisation de λ + R. La confluence vient de Hindley–Rosen (les membres gauches de R sont clos et sans λ). Point à écrire : un lemme de standardisation avec la règle E.
- **L2 (bonne formation invariante).** « t est une wff » est stable par \~ : une wff est un arbre fini rigide de symboles, donc ses sous-termes sont observés par E2, par induction sur la taille. Vrai aussi pour la clôture de Howe de L4.
- **L3 (non-trivialité).** `I ≁ thm bot`. On applique les deux termes à `p1` : `I p1 → p1`, constante bloquée de tête `p1` sans argument ; `thm bot p1` est une constante bloquée de tête `thm`. Les têtes diffèrent, donc E2 échoue.
- **L4 (\~ est une congruence).** Méthode de Howe : on montre que la clôture \~ᴴ est une bisimulation. La non-monotonie de E est sans danger ici, car ses conditions portent sur des arbres de wff finis et rigides (L2). La non-linéarité de MP devient inoffensive modulo \~, puisque deux copies d'un même terme sont \~-équivalentes.
- **L5 (les axiomes tiennent).** Pour chaque axiome `A_k = B_k` et tous P, Q clos, `A_k P Q` et `B_k P Q` ont un réduit commun. Analyse par cas : P, Q wff ; P ou Q junk ; cas mixtes. On conclut avec L1. C'est la version ouverte de la vérification des 1826 instances closes déjà faite.
- **L6 (théorie et cohérence).** ≈ est une λη-théorie qui contient les axiomes de D⁺ᵀ, est stable par application, et vérifie `thm bot ≉ I`. Donc `thm bot = I` n'est pas démontrable : D⁺ᵀ est cohérent.

### Statut

- Faits : L2, L3, et L5 (analyse par cas, vérifiée sur 1826 instances closes).
- Esquissés : L1 et L4.
- Risques : (a) la standardisation en présence de E, règle non monotone (`prop t Z → prop t ◦` quand t n'est pas une wff) ; (b) la preuve de Howe avec une règle dont la condition est un test de forme, à traiter comme une règle à garde décidable ; (c) le lien avec le système d'origine (identification directe `φ = I`, sans `thm`), non couvert.

### Variante : équivalence contextuelle

Observable « se réduit à `I` ». La congruence est par définition, ω aussi, et `thm bot` est séparé de `I` trivialement. La difficulté se déplace vers le lemme de contexte (il suffit de tester sur des arguments clos).

## Standardisation : analyse et réparation

*Section remplacée (voir la preuve par modèle). Conservée comme trace de l'exploration.*

Suite de la bisimilarité applicative. On garde `thm` (la version d'origine sans `thm` est mise de côté). Notation : M ↠ N = réduction en un nombre quelconque de pas de βη + R. La règle `I x → x` est un cas de β, car I = `[*]` est une abstraction.

### 1. Ce qu'il faut

- **Pour L1** (conversion ⊆ \~) : stabilité des observables. Si M atteint un observable et M ↠ Z, alors Z atteint un observable de même forme, à arguments reliés par ↠.
- **Pour L4** (Howe) : en plus, une décomposition de tête. Si `L1 L2` atteint un observable, on sait d'où il vient.

### 2. Pourquoi la version naïve échoue

- **(a) « Bloqué » n'est pas stable pour `thm` et `prop`.** `thm p1 ((λz. thm p1) q)` a l'air bloqué, mais se réduit en `thm p1 (thm p1)`, puis (H) en `thm p1 I`. Avec une tête constructeur (`imp`, `bot`, `p1`…) rien de tel : seuls les arguments bougent.
- **(b) Pas d'orthogonalité.** Les motifs de H et MP sont imbriqués (`thm a (thm b)`) et se chevauchent (MP contient un redex H). Les théorèmes de stratégie de type Huet–Lévy ne s'appliquent pas.
- **(c) La règle E, telle que je l'avais écrite, est fausse sur des termes non normalisés.** Prenons t = `λx. p1 x`. Ce n'est pas une wff, mais t se réduit par η en `p1`, qui en est une. Or P donne `prop p1 Z → I Z → Z`, alors qu'E donnerait `prop t ◦ ↠ prop p1 ◦ → ◦`. Les résultats Z et ◦ ne sont pas joignables. **Correction nécessaire** : la condition « non wff » doit porter sur une forme normale.

### 3. Réparation (trois changements)

- **(R-a) E stratifiée.** Soit R₀ = βη + P, T, H, MP (sans E), confluent par Hindley–Rosen. La règle devient E′ : `prop t Z → prop t ◦` quand t est **clos, R₀-normal et n'est pas une wff**. La condition est stable : un terme normal ne bouge plus, et un terme clos ne change pas par substitution. E′ remplace l'ancienne E.
- **(R-b) Observables rigides.**
  - Obs1 : `K M⃗` avec K un symbole inerte (`imp`, `bot`, `p1`..`p3`, `◦`, constructeurs `;` et `=`, etc.), arguments quelconques.
  - Obs2 : `d N⃗` avec d ∈ {`thm`, `prop`}, le terme entier étant en forme normale.
  - Les abstractions ne sont pas observées directement : c'est le rôle de E1.
- **(R-c) Évaluation non déterministe.** M ⇓ w ssi M ↠ w avec w observable. Aucune stratégie. Un terme dont un argument de `thm` ou `prop` n'a pas de forme normale n'a aucun observable (même classe que Ω).

**Lemme de rigidité.** Un Obs2 est normal, donc n'a aucun réduit. Les réduits de `K M⃗` sont les `K Z⃗` avec M\_i ↠ Z\_i : K est une constante, il n'y a ni redex en tête ni η possible.

### 4. Théorème (L1) : la conversion est incluse dans \~

Hypothèse (C) : λ + R′ est confluent sur les termes clos. Soit ≡ la relation « M et N ont un réduit commun ». C'est une bisimulation.

- **E1.** Si M ↠ Z ↞ N, alors `M P ↠ Z P ↞ N P`.
- **E2.** Supposons M ↠ `K M⃗` et M ↠ Z ↞ N. Par (C), `K M⃗` et Z ont un réduit commun W. Par rigidité, W = `K W⃗` avec M\_i ↠ W\_i. Comme N ↠ Z ↠ W, N atteint l'observable `K W⃗`, et M\_i ≡ W\_i. Cas Obs2 : `d n⃗` est normal, donc W = `d n⃗` et N ↠ `d n⃗` directement.

Donc ≡ ⊆ \~, et un pas de réduction relie des termes ≡. **Aucune standardisation n'est nécessaire pour L1** : la définition par ↠ (au lieu d'une stratégie) la rend inutile. La difficulté se déplace vers (C) et vers L4.

### 5. Confluence (C) : état

- **R₀ seule.** Membres gauches clos et sans λ, chaque pas diminue la taille (donc Newman). Paires critiques : H/MP, joignables, vérifiées sur le prototype. Commutation avec βη : un redex R clos est insensible à la substitution et au copiage, et aucun membre gauche ne chevauche un redex β ou η (têtes constantes).
- **E′.** Linéaire à gauche. Chevauchements :
  - avec P (`prop φ` est un préfixe de `prop t Z`) : exclus, φ wff contre t non wff ;
  - avec T, H, MP : têtes différentes ;
  - à l'intérieur de t (clos, R₀-normal) : seuls des redex E′ imbriqués restent possibles, et ils sont joignables ;
  - à l'intérieur de Z : effacé, les deux branches donnent `prop t ◦`.
- **À écrire :** le lemme de stratification (la condition R₀-normal de E′ est préservée par les pas E′ internes). Je ne l'ai pas relancé sur le prototype avec E′ : il testait déjà la normalisation avant E, mais je n'ai pas vérifié qu'il suit exactement E′.

### 6. Effet sur L5

- **P et Q normalisants.** On réduit d'abord les arguments vers leurs formes normales. Les règles ne distinguent que « wff ou non » (E′, P) et *quelle* wff (T, H, MP) : les représentants testés (1826 instances) suffisent, à justifier par un argument d'uniformité.
- **P ou Q sans forme normale.** Les deux membres ont la même tête `prop` bloquée sur un argument qui n'atteint jamais de forme normale. Aucun observable à aucune profondeur applicative : ils sont dans la classe ⊥, et la relation « sans observable à toute profondeur » est une bisimulation.

### 7. Ce qui reste (L4)

- **Décomposition de tête avec symboles définis.** Dans `d n⃗ L2`, l'application peut créer un redex en tête (H et MP demandent que L2 atteigne `thm b`). Plan : traiter `thm` et `prop` comme des constantes à δ-règles de motifs rigides, comme dans les traitements de Howe pour PCF. Les motifs sont des arbres de wff finis, que \~ᴴ préserve par L2.
- **η.** Il faut garder η dans ↠ pour avoir `λx. p1 x ≈ p1`. Howe demande alors le postponement de η (M ↠ N par βη implique M ↠β·↠η N, classique), à intégrer dans la décomposition de tête. C'est le risque principal.

### Statut

L1 est prouvé sous (C). Le risque (a) de la section précédente (standardisation avec E non monotone) est remplacé par deux points plus précis : le lemme de stratification pour (C), et η/Howe pour L4. J'ai aussi trouvé et corrigé une vraie erreur de la règle E (cas (c)).

## Lemme de stratification : faux tel quel, supprimé en déplaçant E dans le modèle

*Section remplacée (voir la preuve par modèle). Conservée comme trace de l'exploration.*

Cette section remplace (R-a), la règle E′ et le point « à écrire » du §5 de la section « Standardisation ».

### 1. Le lemme tel qu'annoncé est faux

Il s'agissait de montrer que les pas E′ internes préservent la condition « R₀-normal » de E′. Contre-exemple : soit j = `I` (clos, normal, non wff) et t = `λx. (prop I x) x`.

- t est clos, R₀-normal (le corps `prop I x` contient x, donc pas d'η-redex) et non wff.
- Un pas E′ interne remplace `prop I x` par `prop I ◦`. Le terme devient `λx. (prop I ◦) x`, qui a un η-redex : t′ n'est plus R₀-normal.

Les deux ordres de réduction se rejoignent encore sur cet exemple, mais la preuve par induction du lemme ne tient pas : un pas qui efface un argument peut créer un η-redex. Mieux vaut supprimer le besoin du lemme que le réparer.

### 2. Réparation : E devient une absorption dans l'observation

E n'a jamais été une règle du système D⁺ᵀ. C'était un artifice de ma preuve, pour rendre joignables les instances d'axiomes dont la garde est un terme poubelle. Un modèle a seulement besoin de vérifier les axiomes, donc on peut loger cet artifice dans le modèle.

- **Système de réécriture : R₀ seul** (βη + P, T, H, MP). Confluent par Hindley–Rosen, sans condition sur les formes normales. Plus de stratification, plus de E′.
- **Observable Obs3 (remplace l'ancien Obs2 pour `prop`).** Un terme `prop t Z⃗` où t est clos, normal et non wff, avec `prop t` normal et Z⃗ quelconque (éventuellement vide). L'observation ne retient que t : les arguments suivants sont ignorés.
- **Clause E2 pour Obs3.** Si M ⇓ `prop t Z⃗`, alors N ⇓ `prop t′ Z⃗′` avec t \~ t′ (les deux sont non wff par L2), et symétriquement. Aucune contrainte sur Z⃗ et Z⃗′.
- **Obs1 et Obs2 pour `thm` inchangés.**

Cohérence avec E1 : appliquer `prop t` ou `prop t Z` à un argument W redonne un Obs3 de même t, donc l'absorption est compatible avec la clôture applicative.

### 3. Les preuves se simplifient

- **Rigidité.** Un Obs3 `prop t Z⃗` n'a pour réduits que les `prop t W⃗` avec Z\_i ↠ W\_i : t est normal, et aucune règle de R₀ n'a `prop` en tête avec un argument non wff.
- **L1.** Même preuve qu'avant. Pour Obs3 : si M ↠ `prop t Z⃗` et M ↠ Z′ ↞ N, la confluence de R₀ donne W commun. Rigidité : W = `prop t W⃗`. Alors N ↠ `prop t W⃗`, observable de même t (et t \~ t par réflexivité).
- **L3** (I ≁ thm bot) : inchangé.
- **L5.** Les deux membres d'un axiome, instanciés en P, Q clos, ont même forme normale **modulo absorption** (on remplace tout `prop t Z⃗` où t est normal non wff par `prop t`). Si P ou Q n'a pas de forme normale : classe ⊥, comme avant.

### 4. Vérification sur le prototype (synt3.py)

Regles = R₀ seul. Instances égalité modulo absorption à la place de joignabilité.

- Confluence de R₀ : 1264 termes de test, 0 non confluent (mêmes termes que pour synt2, sans E).
- Axiomes : 1826 instances (MP, K, PIMP, RPA, S ; wff et poubelles dont `I` et `thm bot`), **0 instance en échec** modulo absorption.
- `thm bot` reste en forme normale, distincte de `I`.

### 5. Ce que ça change pour L4

- Howe : la clause Obs3 est simple. La non-monotonie de E disparaît, car l'absorption ne teste que « t est normal non wff », invariant par \~ (L2).
- Il reste les deux points de la section précédente : décomposition de tête avec `thm` (δ-règles à motifs rigides), et postponement de η.

### Statut

Le lemme de stratification n'existe plus : la confluence (C) se réduit à Hindley–Rosen pour R₀. Je n'ai pas écrit en toutes lettres la preuve de commutation de R₀ avec βη (esquissée au §5 précédent : membres gauches clos, sans λ, têtes constantes). Le modèle est plus grossier que la théorie (il identifie `prop t X` et `prop t Y` pour t poubelle), ce qui est sans danger tant qu'il vérifie les axiomes et sépare `I` de `thm bot`.

## L4 : congruence de \~ (méthode de Howe) — diagnostic et nouvelle définition

*Section remplacée (voir la preuve par modèle). Conservée comme trace de l'exploration.*

Cette section corrige deux points des sections précédentes : l'absorption négative (module « Lemme de stratification ») et le plan « postponement de η » du §7 de « Standardisation ». Elle ne contient pas de preuve achevée : elle établit pourquoi le plan précédent ne peut pas passer par Howe, et propose une définition qui évite les obstacles.

### 1. Pourquoi la congruence est indispensable

Les axiomes sont des équations entre termes clos. Par application (règle de congruence du système) on en dérive les instances avec des variables : `A a b = B a b`, puis, par ^a, l'équation entre abstractions. La preuve de correction, par récurrence sur les dérivations, demande donc que ≈ soit stable par application et par abstraction. Aucun contournement.

### 2. Howe remplace la standardisation

Correction de ce que j'avais annoncé : le théorème de normalisation de tête n'est pas nécessaire. Howe procède ainsi :

- On définit la clôture ≲ᴴ de la similarité ≲ par induction sur la structure du terme (clauses Var, Const, Abs, App), avec ≲ᴴ ∘ ≲ ⊆ ≲ᴴ.
- **Lemme de réduction à gauche (LR)** : si M → M′ (un pas, n'importe où dans M) et M ≲ᴴ N, alors M′ ≲ᴴ N. Preuve par induction sur la dérivation de M ≲ᴴ N.
- **Lemme clé** : si M ≲ᴴ N et M atteint une observation, alors N atteint une observation compatible, avec arguments reliés par ≲ᴴ. Preuve par récurrence sur la longueur de la réduction de M, en s'appuyant sur LR à chaque pas, quel que soit l'ordre des pas.
- Conclusion : ≲ᴴ ⊆ ≲, donc ≲ est une congruence. Puis ≈ = ≲ ∩ ≳ (le langage est déterministe à ≡ près).

LR passe pour un pas β (par substitutivité de ≲ᴴ et E1 sur des arguments clos), et pour un pas de R₀ en racine, par un lemme de données closes : si un arbre fini t est ≲ᴴ B, alors B se comporte comme t, nœud par nœud (récurrence sur la taille de t).

### 3. Trois obstacles

- **(O1) η.** LR pour un pas η demande de déduire A ≲ᴴ N de « pour tout Q clos, A Q ≲ᴴ N Q ». Ce n'est pas dérivable : ≲ᴴ est défini par la structure du terme, il n'est pas extensionnel. Donc η ne peut pas figurer dans la réduction utilisée par Howe.
- **(O2) Le test « wff » doit être invariant par η.** Si η n'est que sémantique, `λx. p1 x` est un terme normal non wff, donc absorbé, alors que `p1` donne `prop p1 Z → Z`. Mais le système contient η (βη est dans `red`), donc `prop (λx. p1 x) = prop p1` y est dérivable. Le test d'être une wff doit passer par l'observation de l'argument, pas par sa forme syntaxique.
- **(O3) L'absorption est une observation négative.** « t n'est pas une wff » n'est pas monotone pour une similarité. Exemple : `imp a Ω` n'est pas une wff, mais `imp a Ω ≲ imp a b` (Ω ≲ tout), et `imp a b` est une wff. L'observation absorbée de `prop (imp a Ω)` ne se transfère pas à `prop (imp a b) ↠ I`. Howe (version similarité) exige des observations monotones.

### 4. Nouvelle définition : observations positives, par évidence

- **Constantes génériques.** On réserve des constantes ⋆₁, ⋆₂, … qui n'apparaissent dans aucun terme de départ. Un terme M a l'observation (K, Q⃗) s'il existe k et des génériques frais tels que M ⋆₁…⋆ₖ ↠ K Q⃗ ⋆₁…⋆ₖ, où ↠ n'utilise que β et les règles δ ci-dessous. L'ensemble des observations est invariant par η par construction : `λx. K a x` et `K a` ont les mêmes observations à tout niveau k.
- **Évidence d'un terme t** : trois classes, toutes positives (conservées vers le haut par ≲).
  - wff(φ) : t a l'observation (imp, \[t₁, t₂\]) avec t₁, t₂ d'évidence wff(a), wff(b), ou (bot, \[\]), ou (p\_i, \[\]). Définition inductive, donc finie.
  - poubelle : t a une observation (K, Q⃗) avec K hors {imp, bot, p\_i}, ou une arité incorrecte (par exemple `imp a`), ou un sous-arbre poubelle à profondeur finie.
  - sinon : aucune évidence (le terme est ⊥ pour `prop` et `thm`).
- **Règles δ par évidence.**
  - `prop t ⇒ I` si t a l'évidence wff(φ) ; `thm t ⇒ I` si t a l'évidence wff(φ) avec φ tautologie.
  - H et MP : mêmes conditions, sur les évidences des arguments.
  - `prop t Z⃗` avec t poubelle : observation (prop, ♮), qui ne retient que la tête et ignore t et Z⃗. Elle est positive, car l'évidence « poubelle » est conservée par ≲.
  - Pour t sans évidence : aucune observation.
- **Clauses de similarité.** E1 inchangé (pour tout P clos, M P ≲ N P). E2 : si M a l'observation (K, Q⃗), alors N a l'observation (K, Q⃗′) avec Q\_i ≲ Q′\_i.
- **η** devient un théorème : `λx. A x ≈ A`, car les deux ont les mêmes observations à tout niveau.

Ce que ça règle : (O1) aucun pas η dans LR ; (O2) le test wff passe par l'observation, donc invariant par η ; (O3) les trois classes d'évidence sont positives, donc compatibles avec Howe. La substitution de termes à une constante générique préserve les réductions, car aucun membre gauche de R₀ ne mentionne de générique.

### 5. Ce qui reste à prouver

- **L1 pour la nouvelle sémantique** : la conversion βη + R₀ (en tant que relation de conversion) est incluse dans ≲. Il faut que les pas R₀ littéraux soient des cas des règles δ par évidence (immédiat : un arbre littéral a l'évidence correspondante), et η par le théorème ci-dessus.
- **LR pour une règle δ** : généraliser le lemme de données closes aux évidences. Si t a l'évidence φ et t ≲ᴴ B, alors B a l'évidence φ.
- **Cas de base du lemme clé** pour les observations ordinaires et pour l'observation absorbée.
- **L3 et L5 pour la nouvelle ≈.** Le prototype (synt3.py) couvre la couche du premier ordre (wff / poubelle) ; il ne couvre pas les termes avec λ.
- Passage de ≲ à ≈ = ≲ ∩ ≳ (déterminisme à ≡ près).

### Statut

Aucun théorème nouveau n'est démontré ici. J'ai établi que l'absorption négative combinée à η dans la réduction est incompatible avec la méthode de Howe, et que la standardisation n'est pas nécessaire. La définition du §4 est cohérente avec les trois obstacles, mais ses lemmes (§5) ne sont pas encore écrits. Risque principal : la clause « poubelle » doit rester positive quand l'arbre contient des termes divergents.

## Cohérence de D⁺ᵀ : preuve par modèle (domaines de Scott)

En essayant d'écrire les lemmes de Howe, j'ai vu qu'un modèle sémantique donne la cohérence de D⁺ᵀ directement, sans réécriture, sans bisimilarité, sans standardisation. Les sections « bisimilarité applicative », « Standardisation », « Lemme de stratification » et « L4 : Howe » ne sont plus nécessaires pour la cohérence. Je les laisse comme trace de l'exploration.

### 1. Énoncé

**Théorème.** Il existe un modèle M de λβη dans lequel tous les axiomes de D⁺ᵀ sont vrais pour tout environnement, et dans lequel `thm bot` ≠ `I`. Donc, si les règles du système sont correctes pour M (§5), `thm bot = I` n'est pas dérivable.

### 2. Construction

- **Le domaine T des arbres partiels.** Signature Σ : `imp` (arité 2), `bot`, `p1`, `p2`, `p3` (arité 0), plus un symbole inerte par autre constante du système (`;`, `=`, etc.). T = arbres sur Σ dont les feuilles peuvent être ⊥, ordonnés par remplacement de ⊥. C'est un cpo pointé dénombrable. Un arbre total fini est compact et maximal : ↑w = {w}, donc c'est un ouvert de Scott.
- **Le modèle D = D∞.** On prend D₀ = T, e₀(d) = λx.d, p₀(f) = f(⊥), et D\_{n+1} = \[D\_n → D\_n\]. La limite inverse D∞ vérifie D∞ ≅ \[D∞ → D∞\] dans la catégorie des ω-cpos (Scott, Plotkin, Smyth–Plotkin). C'est donc un modèle extensionnel de λβη, avec application continue, monotone, et ⊥ x = ⊥. T est un rétracte de D : il y a ι : T → D et r : D → T avec r∘ι = id et ι(⊥) = ⊥.
- **Constantes.** `imp` = Ψ(λa. Ψ(λb. ι(imp(r a, r b)))). `bot`, `p_i` et les symboles inertes : ι de l'arbre correspondant (les symboles d'arité n > 0 comme `imp`). Alors r(`imp a b`) = imp(r a, r b).
- **Gardes.**
  - `prop` = Ψ(λd. I si r(d) est une wff totale, ⊥ sinon).
  - `thm` = Ψ(λd. I si r(d) est une tautologie classique totale (bot = faux), ⊥ sinon).
  - Ce sont des éléments de D car l'ensemble des wff totales et celui des tautologies sont ouverts.

**Lemme (continuité).** Soit U un ouvert de T formé d'arbres totaux. Alors g(d) = I si r(d) ∈ U, ⊥ sinon, est continue. Preuve : monotone, car si r(d) ∈ U (maximal) et d ⊑ d′, alors r(d′) = r(d) ∈ U, d'où g(d) = I = g(d′), et g(d) = ⊥ ⊑ g(d′) sinon. Pour une chaîne dirigée d\_i de sup d avec r(d) ∈ U : r est continue, donc r(d) = sup r(d\_i) est un arbre compact, donc égal à un r(d\_i), et g(d\_i) = I = g(d) pour ce i. ∎

La monotonie vient de ce que les non-wff sont envoyées sur ⊥, le plus bas des résultats : c'est ce qui remplace l'absorption négative qui coinçait Howe.

### 3. Vérification des axiomes

Soient a, b, c des éléments quelconques de D (environnement quelconque) et w\_a = r(a), etc.

- **Garde non wff.** Si r(a) n'est pas une wff totale, `prop a` = ⊥, donc `prop a (…)` = ⊥ des deux côtés de l'équation. Idem pour b, c.
- **Gardes wff.** `prop a` = `prop b` = I, et il reste à comparer les corps. Chaque corps est calculé par les arbres r(…), qui sont totaux.
  - **PBOT** : `prop bot` = I, car bot est une wff totale.
  - **PIMP** : `imp a b` est une wff totale, donc `prop (imp a b)` = I.
  - **AK, AS, RPA** : le corps est `thm φ` avec φ tautologie classique (AK, AS, double négation), donc I, ce qui est le membre droit.
  - **MP** (équation `thm (imp a b) (thm a (thm b)) = thm (imp a b) (thm a I)`) :
    - imp w\_a w\_b tautologie et w\_a tautologie : alors w\_b tautologie, donc les deux membres valent I·(I·I…) = I (membre gauche : I (I (I)) = I ; membre droit : I (I I) = I) ;
    - imp w\_a w\_b tautologie et w\_a non tautologie : `thm a` = ⊥, les deux membres valent ⊥ ;
    - imp w\_a w\_b non tautologie : `thm (imp a b)` = ⊥, les deux membres valent ⊥.

(Les atomes : `prop p_i` = I, car p\_i est une wff totale.)

**Test fini du §3 (modele\_fini.py).** Le calcul par cas ci-dessus a été codé sur un modèle fini qui n'en garde que les règles : deux valeurs, `[*]` et ⊥ ; `[*] x = x` ; ⊥ x = ⊥ ; `prop` vaut `[*]` sur une wff et ⊥ sinon ; `thm` vaut `[*]` sur une tautologie et ⊥ sinon ; `imp a b` n'est une wff que si a et b en sont.

- **Éléments.** 148 : toutes les formules de profondeur 2 sur `p1`, `p2`, `bot`, plus un élément non wff.
- **Résultat.** PIMP, AK, AS, RPA et MP : 3 307 652 instances, 0 échec.
- **Le test discrimine.** L'axiome pris isolément, `thm b = [*]`, est faux pour 71 éléments sur 148. La conclusion de MP sans ses hypothèses, `thm (imp a b) (thm a (thm b)) = [*]`, est fausse pour 15 975 couples. C'est pourquoi le §5 raisonne sur les clauses entières.
- **Limite.** Ce test valide le calcul par cas, pas l'existence du modèle D∞ (voir §7).

**Conclusions attendues des clauses** (à comparer avec la sortie du système ; parenthèses obligatoires après `^a`, car `^x a b` équivaut à `(^x a) b`). Pour chaque clause : expression, puis conclusion gauche, puis conclusion droite.

- **MP** : `^a ^b (prop a (prop b (thm (imp a b) (thm a (thm b = [*])))))` ; gauche `[[prop '* (prop * (thm (imp '* *) (thm '* (thm *))))]]` ; droite `[[prop '* (prop * (thm (imp '* *) (thm '* [*])))]]`.
- **AK** : `^a ^b (prop a (prop b (thm (imp a (imp b a)) = [*])))` ; gauche `[[prop '* (prop * (thm (imp '* (imp * '*))))]]` ; droite `[[prop '* (prop * [*])]]`.
- **AS** : `^a ^b ^c (prop a (prop b (prop c (thm (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) = [*]))))` ; gauche `[[[prop ''* (prop '* (prop * (thm (imp (imp ''* (imp '* *)) (imp (imp ''* '*) (imp ''* *))))))]]]` ; droite `[[[prop ''* (prop '* (prop * [*]))]]]`.
- **RPA** : `^a (prop a (thm (imp (imp (imp a bot) bot) a) = [*]))` ; gauche `[prop * (thm (imp (imp (imp * bot) bot) *))]` ; droite `[prop * [*]]`.
- **PIMP** : `^a ^b (prop a (prop b (prop (imp a b) = [*])))` ; gauche `[[prop '* (prop * (prop (imp '* *)))]]` ; droite `[[prop '* (prop * [*])]]`.

Si la sortie diffère, le §3 vérifie la mauvaise équation.

### 4. Non-trivialité

r(bot) = bot est total, wff, non tautologie, donc `thm bot` = ⊥. Or I ≠ ⊥ : appliqués à ι(bot), I donne ι(bot) et ⊥ donne ⊥, qui diffèrent. Donc `thm bot` ≠ I dans M.

### 5. Correction des règles (à relire)

On montre par récurrence sur les dérivations que, pour toute expression x engendrée à partir des axiomes de D⁺ᵀ pris comme atomes (chaque clause entière, jamais ses nœuds = isolés) par application, \[ \], ', l'opérateur de réduction et ;, les termes left(x) et right(x) ont la même valeur dans M pour tout environnement.

- Réflexivité, β, η, application et abstraction (ξ) : M est un modèle extensionnel de λβη.
- Transitivité généralisée `;` avec réduction : l'égalité dans M est transitive, et la réduction βη (avec `I x → x`) est valide dans M.
- Application de conclusions composante par composante (`a (b = c)` a pour conclusion celle de `a b = a c`) : M valide la congruence.
- Axiomes : §3.

Point à relire : la preuve suppose que les règles du système sont exactement celles ci-dessus, et que `red` n'inclut que βη. Je l'ai vérifié sur le résumé que j'ai du système, pas sur le texte complet des définitions.

**Correction d'une erreur de formulation.** Dans une clause comme `thm (imp a b) (thm a (thm b = I))`, le nœud interne `thm b = I` est un axiome pris isolément, et il est faux dans M quand b n'est pas une tautologie. L'induction ne porte donc pas sur tous les sous-termes, mais sur les expressions construites à partir des clauses entières. Cela suffit : les opérations du système combinent les expressions sans jamais les démonter, et la conclusion d'une clause se calcule par la récurrence de left et right. Elle vaut (clause avec `thm b`, clause avec I), ce qui est exactement l'équation vérifiée au §3. Le cas d'échec de ; donne une conclusion de la forme (t, t), vraie dans M quelle que soit l'interprétation des nœuds inertes.

### 6. Conséquences

- **Correction logique** : si `thm φ = I` est dérivable pour une wff close φ, alors φ est une tautologie classique. Réciproquement (complétude), chaque tautologie se dérive depuis les axiomes de Hilbert par MP (à vérifier).
- **Lien avec le théorème négatif** : il excluait un modèle des gardes inconditionnelles. Avec les gardes strictes, M existe : une garde échoue en donnant ⊥, pas I.
- **ω et équations ouvertes** : automatiquement valides, car M est un vrai modèle λ (pas besoin de règle ω ni de bisimilarité).

### 7. Ce qui reste

- Références pour les faits classiques utilisés. (1) D∞ sur un cpo pointé quelconque : Scott a montré que tout cpo pointé D se plonge dans un cpo pointé D∞ isomorphe à son espace de fonctions continues \[D∞ → D∞\] (notes de cours CS611, Cornell, 2006, qui rappellent la construction avec e₀ constante et p₀ évaluation en ⊥ ; même choix de e₀ et p₀ dans la construction de Scott formalisée dans arXiv 2301.12405, §5.1). (2) Le rétracte : dans les mêmes notes, e₀→∞(d) = (d, e₀(d), …) et p∞→0((d\_n)) = d₀, d'où r∘ι = id. (3) Cadre catégorique : Smyth et Plotkin, The category-theoretic solution of recursive domain equations, SIAM J. Comput. 11(4), 1982, qui cite l'équation D ≅ (D → D) pour le λ-calcul non typé ; Plotkin, Tω as a universal domain, J. Comput. System Sci. 17, 1978, pour les limites inverses sur des cpos. (4) Version d'origine pour les treillis complets : Scott, Continuous lattices, 1972 ; et Barendregt, The Lambda Calculus, 1984 (numéro de chapitre non vérifié, non utilisé ici : les sources ci-dessus suffisent). (5) Un objet réflexif d'une catégorie cartésienne fermée est un modèle du λ-calcul (voir la définition dans Salibra et al., arXiv 0904.4756) ; l'extensionnalité vient de l'isomorphisme D∞ ≅ \[D∞ → D∞\]. Le cas D₀ = T (cpo pointé qui n'est pas un treillis) est vérifié dans ces sources : Scott a montré que tout cpo pointé se plonge dans un D∞ isomorphe à \[D∞ → D∞\] (notes Cornell CS611) ; arXiv 1906.05729 prend D₀ = N⁺ avec les mêmes e₀, p₀ ; arXiv 2301.12405, th. 5.1.16, donne l'isomorphisme pour un dcpo pointé quelconque.
- Relire §5 avec les définitions exactes de `;`, de `red` et de conclusion.
- **Version d'origine sans `thm`** (identification directe φ = I) : la construction ne s'applique pas telle quelle, car une formule vraie devrait valoir I, alors qu'ici les wff sont des arbres injectifs. Il faudrait un modèle où les formules sont des valeurs de vérité. Non traité.

**Travaux apparentés (logique combinatoire illative).** Barendregt, Bunder et Dekkers (J. Symb. Logic 58(3), 1993, pp. 769-788) et Dekkers, Bunder et Barendregt (J. Symb. Logic 63(3), 1998, pp. 869-890) interprètent le fragment {⊃, ∀} de la logique intuitionniste dans des systèmes illatifs (λ-calcul non typé avec constantes Ξ, H, L), de deux façons : une traduction directe, où les dérivations ne sont pas traduites, et une traduction propositions-comme-types, où elles deviennent des combinateurs. Les deux sont complètes, ce qui entraîne la cohérence des systèmes. Le paradoxe de Curry y est évité par des conditions de la forme LX (« X est un ensemble ») et H(·) (« X est une proposition »), analogues à nos gardes `prop`. Czajka (arXiv 1202.3672) donne un système classique avec l'axiome de double négation ΞH(λx.((x⊃⊥)⊃⊥)⊃x), de même forme que RPA, et en prouve la cohérence par un modèle ; sa Remarque 3.7 reconstruit le paradoxe de Curry (Υ = Υ ⊃ X) dans les modèles sans la condition LX. Différences avec la logique démonstrative : chez eux une preuve est une dérivation du métalangage ou un λ-terme dont le typage est garanti par une dérivation ICL, alors que chez nous la conclusion est calculée par `left`/`right`, avec `;` et `$`, sans typage ni contexte d'hypothèses. Rien de comparable à `;` n'a été trouvé dans ces textes (lecture des articles de 1993 et 1998 et de l'article de Czajka ; recherche non exhaustive). Leur difficulté sur le modus ponens (variables propositionnelles de l'antécédent absentes du conséquent) et l'hypothèse de domaines non vides pour PRED seront à reprendre si des quantificateurs sont ajoutés.

*Test du paradoxe de Curry.* Avec Υ = W W, W = `^y (imp (y y) p1)`, on a Υ ≡ `imp Υ p1` (comparaison bornée, saine). Trois tentatives d'obtenir une démonstration de conclusion `(prop Υ, [*])` échouent : `$(PIMP Υ p1)` a une conclusion existante mais gigantesque (Υ n'a pas de forme normale) ; la décharge de la garde par une variable libre `g` rend `;` trivial (`g` conclut seulement `g = g`) ; le point fixe Θ F a pour conclusion un terme non réduit, non équivalent à `(prop Υ, [*])`. Raison : la conclusion se calcule sur la structure de l'expression et `^g` ne donne pas à `g` la conclusion d'une démonstration, d'où l'absence d'introduction de l'implication sur un terme quelconque. Ce n'est pas une preuve d'impossibilité ; la non-dérivabilité de `thm bot` repose sur le modèle D∞.

## Clarification sur ' et tests de vérification (par l'auteur)

**Le symbole '.** C'est le successeur des indices de De Bruijn : `'*`, `''*`, `'''*`, etc. Il ne s'applique normalement qu'à un indice, même si rien ne l'impose formellement. Le terme `^x (f (x = a))` se traduit donc en `[f (* = a)]`, car f et a sont des symboles clos, sans `'`. J'avais écrit `'f` et `'a` à tort. De plus `'f` n'est pas équivalent à `f` : l'implémentation ne simplifie pas `'f`.

**Tests.** L'auteur a exécuté six expressions, dont cinq que j'avais proposées avec mes prédictions.

- `^x (f (x = a))`, soit `[f (* = a)]` : prouve `[f *]` = `[f a]`. Conforme à ma prédiction une fois `'f` corrigé en `f`. La forme avec `'` (`['f (* = 'a)]`) prouve `['f *]` = `['f 'a]`.
- L'expression 2 (réduction β sous un axiome, avec `['f *]`) prouve `'f a` = `'f b`, et non `f a = f b`, puisque `'f` n'est pas `f`.
- `(f = g) ; (['g *] = h)` : l'η-réduction contracte `['g *]` en `'g`, qui n'est pas équivalent à `g`. Le `;` échoue donc, et la conclusion est triviale. Ma prédiction `f = h` supposait `'g` = `g`.
- `((h = [*]) c) ; (h (c = [*])) ; ((h = [*]) [*])` : prouve `[*] c` = `[*] [*]`, comme prédit (mécanisme de décharge de l'hypothèse, celui du modus ponens).
- `(a = b) ; (c = d)` : conclusion triviale `(a = b) ; (c = d)` des deux côtés, comme prédit (nœuds inertes).

Sur les trois derniers points, left, right et `;` se comportent comme ma preuve de cohérence le suppose. Les deux écarts viennent de mon mauvais usage de `'`.

**Impact sur la preuve par modèle.** Aucun. La clause `'` du tableau est la lecture d'un indice sous un lieu supplémentaire, et la preuve ne porte que sur des expressions bien formées (`'` seulement devant des indices), ce qui est le cas des clauses de D⁺ᵀ écrites avec des variables nommées.

**Tests encore possibles.** `(f = g) ; ([g *] = h)` : j'attends `f = h`, car `[g *]` se contracte en `g`. Et la version de la dérivation de décharge précédée de l'opérateur de réduction : j'attends `c = [*]`.

## Complétude de D⁺ᵀ et test de bout en bout

**Test de bout en bout (par l'auteur).** Une dérivation de 60 définitions `& nom (expr).` de `thm (imp p1 p1) = [*]` (clauses AS, AK, MP, PIMP, P1, gardes déchargées) a été exécutée sur le système de l'auteur : la conclusion obtenue est `thm (imp p1 p1) = [*]`, comme prévu.

**Énoncé.** Pour toute tautologie classique φ sur `imp`, `bot`, `p1..p3`, il existe une expression de conclusion `(thm φ, [*])`.

**Lemme 1 (décharge).** Soit une expression de conclusion `(G₁(…(Gₙ X)), G₁(…(Gₙ Y)))` et des preuves `gᵢ` de conclusion `(Gᵢ, [*])`, les `Gᵢ` étant de la forme `prop ψ` ou `thm ψ` avec ψ normal. Pour chaque garde, `$(g Y)` conclut `(G Y, Y)`. Un `;` (cas a≡c, prioritaire) avec `$(g X)` donne `(G Y, X)`, un second avec `$(g Y)` donne `(X, Y)`. En itérant, on obtient une expression de conclusion `(X, Y)`.

**Lemme 2 (bonne formation).** Pour toute formule ψ, il existe une preuve de `(prop ψ, [*])` : axiomes pour les atomes et `bot`; pour `imp a b`, `$(PIMP a b)` déchargé par les preuves de `prop a` et `prop b` (Lemme 1).

**Preuve de l'énoncé.** Les axiomes AK, AS, RPA (`imp (imp (imp a bot) bot) a`) avec MP sont complets pour la logique classique. Soit une suite de Hilbert de φ. Par récurrence, chaque formule ψ de la suite reçoit une preuve de `(thm ψ, [*])` : une instance d'axiome s'obtient par `$(AK a b)`, `$(AS a b c)` ou `$(RPA a)` déchargé par les gardes `prop` (Lemmes 1 et 2); un pas MP s'obtient par `$(MP a b)` déchargé dans l'ordre par `prop a`, `prop b`, la preuve de `thm (imp a b)` et celle de `thm a`. Avec partage des preuves de `prop`, la taille est O(n·m) pour n formules de taille ≤ m.

**Réciproque.** Si `thm φ = [*]` est dérivable, φ est une tautologie, par le modèle de Scott : `thm φ = I` exactement quand φ est une tautologie. D⁺ᵀ démontre donc exactement les tautologies classiques.

## Note : adéquation et décidabilité de la vérification (mécanisme de base)

*Première note, non démontrée sauf mention contraire.*

**Notion de preuve.** Toute expression est une preuve, y compris `thm bot = [*]`, qui est un axiome. « Preuve d'une formule » n'a donc de sens que relativement à des axiomes donnés : on considère les expressions engendrées à partir de ces axiomes par application, `^`, `$` et `;`. C'est la classe sur laquelle porte la preuve de cohérence par modèle. La conclusion d'une expression ne dépend d'aucun ensemble d'axiomes global : plusieurs formalismes coexistent sans conflit de syntaxe, mais la cohérence de leur union demande un modèle commun.

**Décidabilité de la vérification (définition idéale).**

- Sans `$` ni `;` : `left` et `right` sont une récursion structurelle, totale et linéaire.
- Avec `$` : `red` calcule une forme normale βη, qui peut ne pas exister, et dont le coût peut être énorme quand elle existe. « `e` a pour conclusion `(L, R)` » est alors semi-décidable.
- Avec `;` : si ≡ est calculée par comparaison de formes normales, `concl` est une fonction partielle récursive, définie exactement quand toutes les normalisations déclenchées terminent. Le vérificateur est correct mais peut ne pas terminer. La convertibilité βη est indécidable en général, et la priorité des quatre cas oblige à savoir qu'un cas échoue avant de passer au suivant.
- Contrairement à LF, il n'y a donc pas de décidabilité générale : il faut la démontrer sur un fragment.

**Implémentation de l'auteur (avec budget).** `red` itère un pas de réduction en mémorisant les termes obtenus, avec deux critères d'arrêt : un terme déjà vu (ce qui couvre les points fixes, donc les formes normales, et les cycles comme Ω = (λx. x x)(λx. x x)) et un budget de 10 000 pas. Elle renvoie toujours un réduct de son argument, normal ou non, et `;` teste ≡ par eqr : identité structurelle, puis identité structurelle après `red`. Conséquences :

- `red` et `concl` sont totales, donc la vérification est décidable, mais la fonction dépend du budget : une expression dont le test ≡ demande plus de 10 000 pas peut avoir une autre conclusion que dans la définition idéale. Tests sur le terme (λx. x x x)(λx. x x x), qui grossit à chaque pas : `$(Ω₃ = a)` prouve `(Ω₃, a)`, `(Ω₃ = b) ; (b = a)` prouve `(Ω₃, a)`, `(Ω₃ = a) ; (Ω₃ = b)` prouve `(a, b)`.
- La solidité du §5 n'est pas affectée : `red(t)` est convertible à `t`, et deux termes dont les résultats de `red` sont identiques sont convertibles. L'≡ implémentée est donc contenue dans βη, à condition que la comparaison finale soit l'identité structurelle des termes (confirmé : c'est eq, et non `contsp`).
- La décidabilité n'implique pas un coût raisonnable : un terme peut grossir fortement en 10 000 pas.

**Précisions après lecture du code.**

- ≡ est `eqr(x, y)` : `eq(x, y)`, sinon `eq` après `reduce` de y, de x, puis des deux, avec arrêt au premier succès. `eq` est l'égalité structurelle, avec raccourci par pointeur ; deux symboles distincts ne sont égaux que s'ils sont le même nœud (symboles internés). Deux côtés identiques ne déclenchent donc aucune réduction, ce qui explique `(Ω₃ = a) ; (Ω₃ = b)` prouvant `(a, b)`.
- `reduce` est `reduce2` avec mémoïsation dans le nœud. `reduce2` s'arrête sur un terme déjà vu au sens de `contsp`, ou après 10 000 pas. Avec `-f`, `contsp` se réduit à `cont` (l'ancien terme est un sous-terme du nouveau) ; sans `-f`, un test de ressemblance de forme s'y ajoute, qui peut arrêter une réduction avant la forme normale.
- Solidité : `eqr(x, y)` implique x ≡βη y, et `red(t)` est convertible à `t`. La complétude par rapport à la convertibilité n'est que partielle.
- Inconnues `ANY` : `eq` peut affecter une inconnue, et l'affectation n'est pas défaite quand le test échoue ou qu'une autre alternative de `eqr` est essayée. Pour une preuve avec inconnues, la conclusion peut donc différer de celle de l'expression instanciée. Hors du fragment sans inconnues ; non testé.
- Vérification expérimentale : les 60 définitions de la dérivation de `thm (imp p1 p1) = [*]`, lancées avec `-f`, donnent exactement les 65 conclusions prédites par une réimplémentation indépendante. En mode par défaut, la conclusion finale `s60` est la même.

**Fragment des dérivations de D⁺ᵀ (esquisse de preuve ci-dessous).** Les symboles `prop`, `thm`, `imp`, … sont inertes, et les seuls λ sont ceux des clauses, appliquées à des données sans λ, et `[*]`. Les seuls redex sont des instanciations de clause et des `[*] x → x`. Il est plausible que `red` termine toujours sur ce fragment ; c'est un lemme à démontrer. Un typage simple par occurrence l'établit (esquisse ci-dessous) ; l'obstacle apparent est que `thm φ` est utilisé tantôt comme fonction, tantôt comme argument.

**Normalisation et borne sur le nombre de pas : définitions et lemme.** Cette sous-section remplace l'esquisse précédente (typage simple), qui n'est plus utilisée : un argument direct suffit.

**Définitions.** Σ est l'ensemble des symboles (inertes : aucune règle de réduction) et I = \[\*\] = λz.z.

- **Δ(k)**, données ouvertes à k variables x₁…x\_k : le plus petit ensemble contenant les symboles, I, les variables x\_i, et les arbres s d₁…d\_n avec s ∈ Σ, n ≥ 1 et d\_i ∈ Δ(k). Une variable ou I n'est donc jamais en tête d'une application. On pose Δ = Δ(0) (données closes normales).
- **Λη** : les termes λx₁…x\_k. d avec k ≥ 0, d ∈ Δ(k), et sans patron η : si k ≥ 1, d n'est pas de la forme f x\_k avec x\_k ∉ FV(f). On a Δ ⊂ Λη et I ∈ Λη. Tout terme de Λη est βη-normal : les seules applications ont un symbole en tête et les seuls λ sont le préfixe et les feuilles I.
- **𝒫** : les termes c δ₁…δ\_n avec c ∈ Λη, n ≥ 0 et δ\_i ∈ Δ.
- **Le fragment 𝔈**, relatif à un ensemble 𝒜 d'axiomes. 𝒜 est un ensemble d'expressions pures (symboles, variables, λ, application et = seulement, sans ; ni $) dont les deux composantes de la conclusion sont dans Λη. 𝔈 est le plus petit ensemble tel que : (E1) 𝒜 ⊂ 𝔈 ; (E2) si E ∈ 𝔈, n ≥ 0 et δ₁…δ\_n sont des expressions pures, sans =, dont le terme est dans Δ, alors $(E δ₁…δ\_n) ∈ 𝔈 ; (E3) si E, E' ∈ 𝔈 et qu'un des quatre cas de ; s'applique, alors (E ; E') ∈ 𝔈.

Ici 𝒜 contient MP, AK, AS, PIMP, RPA et les axiomes d'atomes prop p = \[\*\] : dans leurs corps, les variables n'apparaissent qu'en argument d'un symbole, I qu'en feuille, et le dernier argument n'est jamais la dernière variable (donc pas de patron η). Les dérivations engendrées par les générateurs du document (définitions c = $(clause δ…), puis s = s' ; $(g Y)) sont dans 𝔈 : Y est le dernier argument d'une composante déjà calculée, donc dans Δ.

**Lemme 1 (instanciation).** Soit u₀ = c δ₁…δ\_n ∈ 𝒫.

- (a) Tout terme atteint à partir de u₀ par des pas β ou η s'écrit h δ'₁…δ'\_m avec h ∈ Λη et δ'\_i ∈ Δ, et contient au plus un redex. La réduction est donc unique (la même pour toute stratégie), elle termine, et son résultat est la forme βη-normale de u₀, qui est dans Λη.
- (b) Chaque pas consomme un argument : le nombre de pas est au plus n.
- (c) Dans la suite u₀ → u₁ → … → u\_s, aucun terme n'apparaît deux fois et aucun u\_j ne contient un u\_i (i < j) comme sous-terme.

*Preuve.* Soit u = h δ'₁…δ'\_m de cette forme. Si h ∈ Δ et h ≠ I, u est un arbre de tête symbole à arguments dans Δ, donc u ∈ Δ est normal. Si m = 0, u = h est normal. Sinon h = λx₁…x\_k. d avec k ≥ 1 (I compris, avec k = 1 et d = x₁), m ≥ 1. Les δ'\_i sont normaux, et h n'a ni redex interne (le corps d est dans Δ(k)) ni patron η : le seul redex de u est donc (λx₁. …) δ'₁, en tête de la spine. Sa contraction donne u' = h' δ'₂…δ'\_m avec :

- si k ≥ 2, h' = λx₂…x\_k. d', où d' = d\[x₁ := δ'₁\] ∈ Δ(k−1), car on substitue une donnée close à une feuille variable. Le patron η ne peut pas apparaître : d' = f' x\_k avec x\_k ∉ FV(f') imposerait d = f x\_k avec x\_k ∉ FV(f) (x\_k est différent de x₁, et δ'₁ est clos), ce qui est exclu pour h. Donc h' ∈ Λη ;
- si k = 1, h' = d\[x₁ := δ'₁\] ∈ Δ : c'est δ'₁ si d = x₁, sinon d est un symbole, I, ou un arbre de tête symbole.

Dans les deux cas u' est de la même forme avec m−1 arguments, ou est normal (h' ∈ Δ, h' ≠ I). Cela donne (a) et (b), et le résultat final est dans Λη (soit h avec m = 0, soit u ∈ Δ). Pour (c), notons μ(u) = m, le nombre d'arguments de la spine à tête λ : il décroît strictement, donc les u\_i non normaux sont deux à deux distincts. Si u\_i (non normal) était un sous-terme de u\_j (i < j), son redex serait l'unique redex de u\_j, donc u\_i serait un préfixe h\_j δ'₁…δ'\_p de la spine de u\_j avec p ≤ m\_j, d'où m\_i = p ≤ m\_j < m\_i, contradiction. Un terme normal ne contient aucun redex, donc ne contient pas non plus un u\_i non normal. ∎

**Théorème 2 (clôture et effectivité sur 𝔈).** Pour tout E ∈ 𝔈, la conclusion de E est définie (aucun cas de ; n'échoue) et ses deux composantes sont dans Λη. Chaque nœud $ se calcule en au plus n pas de β, où n est le nombre d'arguments de l'application sous $.

*Preuve.* Par récurrence sur E. (E1) : c'est l'hypothèse sur 𝒜. (E2) : left($(E δ₁…δ\_n)) = red(L δ₁…δ\_n), où L = left(E) est dans Λη par hypothèse de récurrence et left(δ\_i) = δ\_i. Ce terme est dans 𝒫, donc le lemme 1 donne sa forme normale, dans Λη, en au plus n pas ; même chose pour right. (E3) : les quatre composantes a, b, c, d sont dans Λη, donc normales ; pour des termes normaux, red est l'identité et ≡ est l'égalité structurelle, donc le choix du cas de ; est bien défini, et la conclusion est formée de deux de ces composantes. ∎

**Vérification mécanique (script `lemma_check.py`).** Les 584 définitions produites (clauses et axiomes d'atomes, dérivation de p → p, et 30 itérations de dérivations aléatoires utilisant AK, AS, RPA et MP) sont dans 𝔈, et leurs conclusions coïncident avec celles de l'implémentation fidèle. Sur les 1 150 nœuds $ évalués, chaque terme avant réduction est dans 𝒫, il a au plus un redex à chaque étape de la réduction, le nombre de pas est égal au nombre d'arguments (0 pas : 470 cas ; 1 pas : 480 ; 2 pas : 192 ; 3 pas : 8 ; maximum 3, pour AS), et le résultat est dans Λη. Les 470 ; réussissent, avec des composantes dans Λη. Témoins négatifs : \[\* \*\], Ω, ^x (x p1), un patron η et un argument non normal sont rejetés. Cette vérification porte sur des dérivations engendrées ; le théorème 2 porte sur tout 𝔈.

**Conséquences pour l'implémentation.** Pour toute expression de 𝔈 : `red` calcule la vraie forme normale (au plus n ≤ 3 pas pour les clauses actuelles, contre un budget de 10 000), `eqr` entre composantes se réduit à l'égalité structurelle (elle est donc complète sur ces termes), et la vérification est effective. Avec `-f`, le test de boucle (terme déjà vu ou terme en contenant un autre) ne peut se déclencher qu'au point fixe, c'est-à-dire à la forme normale, d'après le lemme 1(c) : un terme contenu dans un autre par pointeur y est aussi contenu structurellement. Sans `-f`, le test de ressemblance de forme de `contsp` n'est pas couvert par le lemme ; vérifié expérimentalement : les 60 définitions de la dérivation de `thm (imp p1 p1) = [*]` donnent des sorties identiques avec et sans `-f`. Hypothèses : les symboles de même nom sont le même nœud (condition de `eq` sur les nœuds SMB), et 𝔈 ne contient pas d'inconnues `ANY`.

**Limites et extensions.** Le théorème ne couvre pas les chaînes où ; échoue (la conclusion contient alors des nœuds ; et $), ni un $ appliqué à des arguments non normaux, ni l'abstraction ^ appliquée à des dérivations. Pour ajouter une clause, il suffit de vérifier que ses composantes sont dans Λη (test mécanique). Pour des clauses de quantification, les arguments δ contiendront des λ (formules à liants) : Δ devra être étendu aux termes λx⃗. d avec d dans Δ, et la clôture par substitution comme la normalité des arguments sont à reprendre.

**Adéquation.**

- *Fidélité* : si une expression engendrée par les clauses a pour conclusion `(thm φ, [*])`, alors φ est une tautologie (modèle de Scott : `thm φ = I` exactement pour les tautologies).
- *Complétude* : toute tautologie a une telle expression (section « Complétude de D⁺ᵀ »).
- *Adéquation forte, à la LF* (bijection entre dérivations de Hilbert et expressions de conclusion donnée) : fausse telle quelle, car une même preuve a plusieurs expressions (chaînes de `;` supplémentaires, abréviations). Elle demanderait de se restreindre à des formes canoniques, comme les formes η-longues de LF.

**Suite.** Reste : étudier le test de ressemblance de forme de `contsp` (mode par défaut), l'effet des inconnues `ANY`, énoncer précisément la forme canonique pour l'adéquation forte, et étendre le fragment aux clauses de quantification.

## Suites possibles

- Rédiger en détail les lemmes techniques A2 à A5 (indices de De Bruijn).
- Voie A explorée (sortes et équations conditionnelles), voie D esquissée (cadre logique). La cohérence de D⁺ᵀ est établie par un modèle de Scott (section « Cohérence de D⁺ᵀ : preuve par modèle »). Les tests des clauses et un test de bout en bout (thm (imp p1 p1) = \[\*\]) ont été validés sur le système de l'auteur, et la complétude de D⁺ᵀ est établie (section « Complétude de D⁺ᵀ et test de bout en bout »). Restent les points ouverts des sections « Voie A » et « Voie D ». Les voies A, B et C et la version sans thm sont mises de côté pour l'instant.
