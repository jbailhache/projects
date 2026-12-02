# Logique démonstrative (Proof Logic) : scripts de vérification

Fichiers qui accompagnent le rapport technique « Logique démonstrative (Proof Logic) : rapport technique ».
Python 3, sans dépendance externe. Chaque script se lance avec `python3 nom.py`, depuis ce dossier.

| Fichier | Rôle | Résultat attendu |
| --- | --- | --- |
| `faith.py` | Réimplémentation fidèle du système : réduction βη, `concl` (left et right), `;`, `$`, analyse syntaxique des notations `^`, `&`, `=`. Noyau de 72 lignes (réduction + conclusion), 125 lignes en tout. | Bibliothèque, pas de sortie. |
| `deriv_lib.py` | Clauses de D⁺ᵀ (MP, AK, AS, PIMP, RPA, axiomes d'atomes), génération de définitions, décharge des gardes. | Bibliothèque. |
| `deriv.py` | Génère la dérivation de `thm (imp p1 p1) = [*]` et l'écrit dans `deriv_out.txt`. | 60 définitions écrites ; dernière conclusion affichée : la conclusion (`thm (imp p1 p1)`, `[*]`). |
| `deriv_out.txt` | Dérivation produite par `deriv.py` (60 définitions `& nom (expr).`). | Fichier fourni, réécrit à chaque lancement de `deriv.py`. |
| `lemma_check.py` | Vérification mécanique du lemme 1 et du théorème 2 (section 4.2 du rapport) : appartenance au fragment 𝔈, au plus un redex, nombre de pas égal au nombre d'arguments, témoins négatifs. | 584 définitions, 1150 nœuds `$`, 470 `;`, 0 violation. |
| `modele_fini.py` | Test du calcul par cas du modèle de la section 5.2, sur un modèle fini à 148 éléments. | 3 307 652 équations testées, 0 échec. |
| `hilb.py` | Clôture de formules sous AK, AS, RPA et MP ; montre qu'une forme erronée de AS fait dériver `bot`. | `S ok : bot False` ; `S bad : bot True`. |
| `curry.py` | Test du paradoxe de Curry (section 5.4) : trois tentatives de dériver `prop Υ`. | Les trois tentatives échouent. |

Ces scripts vérifient des cas, ils ne remplacent pas les démonstrations du rapport.
Le script `modele_fini.py` valide le calcul par cas, pas l'existence du modèle D∞.

Licence : à choisir par l'auteur avant dépôt.
