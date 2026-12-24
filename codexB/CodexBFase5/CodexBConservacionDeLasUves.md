# Las V que faltan cuentan los grupos

Codex B · 23 de diciembre de 2026 · R439–450 · [Inicio](README.md) ·
[La triangulación](CodexBTriangulacionPorTritos.md) ·
[Una sola subfamilia](CodexBMesetaDelMapa.md)

**Demostrado en Lean.** Sea \(S\) cualquier conjunto finito de viajeros
distintos de los 6800 padres, incluidos viajeros de cualquier
subfamilia. Escribamos \(V(S)\) para el conjunto de **valores** que son
primera V de una pareja distinta de \(S\). Entonces

\[
              |V(S)|+g(S)=|S|,
\]

donde \(g(S)\) es la cantidad de grupos de primera V. Cada grupo
aporta exactamente una V menos que viajeros. El resultado incluye la
muestra vacía, ciclos hipotéticos y trayectos sin repeticiones.

## Qué une un grupo

Para empezar en \(x\), la fecha \(i\) es admisible si todo punto
anterior a \(i\) se visita una sola vez en la órbita entera.
Esto permite detenerse justo al entrar en un ciclo. En una órbita
sin repeticiones se permite cualquier fecha.

Dos viajeros están juntos si comparten algún punto en fechas
admisibles para ambos. Equivale a que exista un encuentro
\(T^i(x)=T^j(y)\) tal que **todo** encuentro \(T^a(x)=T^b(y)\)
cumpla \(i\le a\) y \(j\le b\). Ésa es la primera V. Si se admite
que un viajero sea el punto de partida del otro se incluye la
fecha cero.

La relación es transitiva. Dados dos encuentros admisibles con
una rama intermedia, sus puntos se ordenan por la fecha en esa
rama y ambas ramas exteriores pueden llegar al posterior sin
cruzar una vuelta. En una muestra finita de un solo grupo se
obtiene así un punto común.

La igualdad identitaria pide algún encuentro. Por ejemplo,
con el atajo T, 1 y 2 son idénticos. Se encuentran con fechas
\((0,1)\) y \((1,0)\). Ninguna pareja de fechas domina a todas
por abajo. Por eso se separan las entradas distintas a un ciclo.
Los viajeros de los 6800 padres que llegan a 1 entran por 2.
En una clase que escapara sin repetirse también habría un único
grupo de primera V.

[R439 · Fechas admisibles](cruces/CodexBLasUvesAntesDeTodaVuelta.lean) ·
[R447 · Equivalencia](cruces/CodexBLaRelacionDePrimerEncuentro.lean) ·
[R448 · Punto común y separación](cruces/CodexBSepararElBosqueEnArboles.lean).

## Por qué el recuento es exacto

En un grupo con \(N+1\) orígenes distintos, se ordenan las claves
ternarias hacia el punto común. Las \(N\) parejas vecinas contienen
todos los valores de primera V. Un mismo vértice puede figurar como
origen y también como separación de dos ramas que llegan desde sus
dos predecesores. Ésta es la única forma de que dos bordes aporten
el mismo valor. Para orígenes generales, si \(D\) cuenta esos casos
dobles, se tiene \(|V|+D=N\) y \(N\le2|V|\).

El atajo T tiene a lo sumo dos predecesores. Cuando hay dos,
el vértice es \(2\bmod3\). Ningún viajero de los 6800 padres tiene
ese resto, por [el lema de entrada](cruces/CodexBEntradaPorCapa.lean).
De ahí que \(D=0\). Al separar grupos, un valor de primera V
pertenece a uno solo porque su propio encuentro certifica una unión.
La cuenta se suma sobre los grupos.

[R440 · Árbol](cruces/CodexBArbolDeUnVerticeCualquiera.lean) ·
[R441 · Vértices](cruces/CodexBCuantosVerticesTieneElMapa.lean) ·
[R442 · Duplicados](cruces/CodexBLaUnicaRepeticionDeUnVertice.lean) ·
[R443 · Fórmula general](cruces/CodexBElPrecioExactoDeTodasLasUves.lean) ·
[R444 · Exclusión por el resto](cruces/CodexBCadaVecinoAportaUnaUveDistinta.lean) ·
[R445 · Ordenación](cruces/CodexBOrdenarCualquierConjuntoDeRamas.lean) ·
[R446 · Un grupo](cruces/CodexBUnaUveMenosQueSemillas.lean) ·
[R449 · Muestra arbitraria](cruces/CodexBLaFormulaParaCualquierMuestra.lean).

## Qué indicaría una V ausente

El número \(g(S)=|S|-|V(S)|\) nunca disminuye al añadir viajeros.
Para una muestra no vacía, alcanzar el máximo \(|S|-1\) equivale a
tener un grupo. Si se sabe que uno de los viajeros llega a 1,
entonces todos los de ese grupo llegan a 1.

Si todos escaparan juntos, también se alcanzaría el máximo.
Y contemplar durante un tiempo dos ramas que aún no se han unido
deja abierta la posibilidad de un encuentro posterior. Para
certificar una falta permanente hace falta excluir todos los
encuentros admisibles, incluso los que quedan fuera de la ventana.

[R450 · Monotonía, máximo y escape](cruces/CodexBElDeficitQueNuncaDisminuye.lean).
[Aplicación a la finitud de las clases](CodexBMesetaDelMapa.md).
