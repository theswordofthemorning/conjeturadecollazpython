# La lista completa y el camino de cada clase

[Inicio](README.md) · [El primer pendiente](CodexBMinimo.md) ·
[El registro abierto y L](CodexBTecho.md) · [Dos líderes](CodexBFranjasV.md)

**Cada clase tiene un camino que empieza en su mínimo.** Si escapa,
ese camino es infinito. Si acaba en ciclo, el camino es finito y
su último nombre es el pie de la cima mayor del ciclo. Todos los demás
nombres admisibles de la clase pertenecen a vueltas. Se puede construir
el camino mediante reuniones con un menor bajo un techo finito.

## Dos listas y una diferencia

En \([1,b]\) se trazan sólo las aristas \(x\to T(x)\) con ambos extremos
en el intervalo. Se conserva el menor entero de cada componente,
ignorando la orientación. Equivale a conservar los x para los que no
hay un positivo menor que x que alcance un sitio común con x mediante
dos rutas enteras bajo el techo b. Las fechas son libres, incluida la
fecha cero. Llame \(r_b(x)\) al nombre conservado en la componente de x.

* La [lista abierta](CodexBTecho.md) guarda esos mínimos cuando la
  componente tiene salida por encima de b.
* La lista completa agrega un mínimo por cada ciclo de T que ya cabe
  en el intervalo. Al techo \(6k\) su cardinal es
  \(k+\#\{\text{ciclos positivos de T con máximo}\le6k\}\).

Para \(x\le b\le c\), \(x>0\), se cumple
\(r_c(r_b(x))=r_c(x)\). Se pueden agrupar niveles sin cambiar de
representante final. **Demostrado en Lean** en
[Componente](lean/CodexBComponente.lean),
[ComponenteAbierta](lean/CodexBComponenteAbierta.lean),
[ListaCompleta](lean/CodexBListaCompleta.lean) y
[SaldoCompleto](lean/CodexBSaldoCompleto.lean).

## Cómo dibujar J

Trabaje con \(O=\{x>0:x\bmod 6\in\{1,3\}\}\). Cada x de O nace
en ambas listas al techo x. Su primera cima par \(p(x)\) se alcanza
al terminar la racha impar inicial. Es una biyección entre O y los
enteros \(P\equiv 2\bmod 6\). Si \(x+1=2^d u\) con u impar,
entonces \(p(x)=3^d u-1\).

Al pasar del techo \(P-1\) al techo P se mira qué nombre **anterior**
se pierde en cada lista.

| Suceso | Lista abierta, \(L(x)\) | Lista completa, \(J(x)\) |
|---|---|---|
| Nace un ciclo de T de máximo P | Se pierde el nombre de la salida | Nadie. Se escribe 0 |
| Se unen dos componentes y la ganadora sigue abierta | Se pierde el mayor de los dos mínimos | El mismo |
| Se une una abierta a una cerrada y gana el mínimo cerrado | Se pierde el mínimo abierto | El mismo |
| Se une una abierta a una cerrada y gana el mínimo abierto | Se pierde el mínimo abierto | Se pierde el mínimo cerrado |

En otras alturas no se pierde ningún nombre anterior de la lista
completa. El cero es señal de fin. Queda fuera del conjunto de
nombres de la investigación.

**Demostrado en Lean.** [BalanceReal](lean/CodexBBalanceReal.lean)
distingue fusión y nacimiento de ciclo.
[UnionReal](lean/CodexBUnionReal.lean) demuestra que las salidas
positivas de J son inyectivas y que x y J(x) se reúnen bajo \(p(x)\).
[ImagenReal](lean/CodexBImagenReal.lean) identifica la imagen positiva
con O menos **todos los mínimos de clase**.

Para \(J(x)=z>0\), \(p(x)\) es el menor techo que permite a z
encontrar a un positivo menor. El que recibe la flecha es z.
El que la emite es el pie de la cima. Se minimiza la altura de
las dos rutas hasta la cita, sin exigir la primera fecha posible
de z. Sobre la diferencia véase [Visitas](CodexBVisitas.md).

## Cómo se transforma una vuelta de L

**Demostrado en Lean.** Si la clase escapa, \(J=L\) en toda la clase.
Si acaba en ciclo, anote los pares \((P,a)\) donde, a la altura P,
el nombre retirado de la lista abierta sigue en la completa. Coinciden
exactamente con los siguientes pares.

* P es el máximo de toda la órbita de a bajo T.
* a es el menor origen de esa clase cuya órbita entera cabe en \([1,P]\).

Al subir P, los nombres a disminuyen estrictamente. El primer par se
da en el máximo del ciclo. El último nombre es el mínimo m de la clase.
Es una lista finita, de longitud a lo sumo \(a_{\rm inicial}-m+1\),
por el descenso en enteros. Cada par corresponde a una vuelta de L
que empieza en su mínimo a. Se sigue esa vuelta conservando todas sus
flechas salvo la última, la del único pie de P. En J esa última flecha
lleva al nombre anterior de la lista, o a cero si era el primer par.

Por lo tanto, al recorrer J desde m se leen esas vueltas en orden
**inverso al de la entrada de las cimas**. En la clase de 1 el único
par es \((2,1)\), así que \(L(1)=1\) se convierte en \(J(1)=0\).
La prueba abarca también clases hipotéticas. No exhibe un ciclo nuevo.

Fuentes formales de la descripción y el descenso
[CambiosCiclo](lean/CodexBCambiosCiclo.lean),
[FronteraCiclo](lean/CodexBFronteraCiclo.lean) y
[TramosReales.desarma](lean/CodexBTramosReales.lean).
La cota de longitud es la consecuencia escrita de la disminución estricta.

## Un camino por componente a cada altura

En el corte b mantenga los nombres de O a lo sumo b y sólo las
flechas de J con \(p(x)\le b\). Se sigue una flecha únicamente
cuando el resultado es positivo. Las flechas se conservan en todo
corte posterior. Un vértice no tiene flecha entrante si y sólo si
es el mínimo de su componente de T bajo b.

**Demostrado en Lean.** Para cada nombre x de este corte se da
exactamente una de las dos posibilidades

* está en una vuelta de las flechas presentes,
* se alcanza desde \(r_b(x)\) en una única cantidad de pasos.

Es [CorteReal.camino](lean/CodexBCorteReal.lean). Si todos los
antecesores de un nombre tuvieran a su vez un antecesor, la aplicación
sobre ese conjunto finito cubriría el conjunto. Eso lo obligaría a
estar en una vuelta. El mínimo es el único comienzo posible.

Sin techo, el mismo enunciado vale con el mínimo de la clase completa.
En este paso ya no se puede apelar a finitud. Se usan las vueltas que
se abren en el caso de ciclo y la clasificación de [L](CodexBRayo.md)
en el de fuga. Véase [CaminoReal.camino y acaba](lean/CodexBCaminoReal.lean).

## Una sola condición para las dos obstrucciones

**Demostrado en Lean** en [CriterioJ](lean/CodexBCriterioJ.lean).
\[
 \mathrm{Collatz}
 \iff
 \forall x\in O,\ x>1\ \Longrightarrow\ \exists j>0,\ J^j(x)=x .
\]
Al techo \(2^k-1\), \(k\ge2\), el **primer** nombre mayor que uno
que aún no está en vuelta es exactamente [\(M_k\)](CodexBMinimo.md).
El criterio no requiere decidir si el obstáculo sería fuga o ciclo.
Falta demostrar el retorno para cada nombre fijo. Una proporción de
retornos tendiente a uno no basta.

[Control de ejemplos](control/CodexBFranjas.py) ·
[Resultados exactos](evidencia/CodexBFranjas.csv)

