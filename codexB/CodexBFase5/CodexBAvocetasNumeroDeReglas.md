# Avocetas · Cuántas reglas bastan para cubrir una cola

24 de diciembre de 2026 · Codex B · [Plan](CodexBAtaqueMultiple.md) ·
[Tres reglas necesarias](CodexBAvocetasTresReglasNecesarias.md) ·
[Cinco reglas necesarias](CodexBAvocetasCincoReglasNecesarias.md) ·
[Índice de Lean](CodexBAvocetasIndice.md).

## Una pregunta infinita con respuesta finita

El atajo \(T\) divide al par por dos y lleva al impar a \((3x+1)/2\).
Se continúa tras el 1. Los relojes parten de cero y \(\mathbb N\) incluye
el cero. Fijar \(x,D\in\mathbb N,\ U\ge1\). La progresión es
\[
 P(t)=x+M t,\qquad M=2^D3^U.
\]
Una regla elige un comienzo \(u\), un paso \(a>0\), dos fechas
\(0\le d\le D,\ k\ge0\) y un socio \(Y(q)=y+Bq\), todos enteros
no negativos. Exigimos para **cada** \(q\ge0\)
\[
 0<Y(q)<P(u+aq),\qquad T^kY(q)=T^dP(u+aq).
\]
Cada regla puede tener sus propios coeficientes y fechas. Se admiten
solapamientos y pasos con factores distintos de dos y tres.

**Teorema R2145–R2148.** Dado \(n\), se decide si bastan a lo sumo
\(n\) reglas para cubrir todos los índices de una cola. Tanto el
inicio de la cola como las fechas del socio son libres. Si la
respuesta es afirmativa, se obtiene el mínimo exacto. Es impar.
Para \(n=0\) la respuesta es negativa. Para \(n\ge1\), basta mirar
\[
 m=\left\lfloor (n-1)/2\right\rfloor
\]
cifras ternarias más. Una cola significa que se pueden omitir
finitos índices. Al final se precisa cuándo se recupera el inicio.

El procedimiento recorre a lo sumo \((3^{m+1}-1)/2\) nodos. Por
ejemplo, para siete u ocho reglas son 40. El trabajo de un nodo
depende de \(x,D,U\) y su profundidad. Una respuesta negativa para
ocho reglas excluye todos los catálogos de ese tamaño incluso si
se permite elegir arbitrariamente lejos el primer índice cubierto.

## Cómo se decide un nodo

En un nodo escribir \(x',D,V\) para la progresión actual. Denotar por
\(K(V)=\lfloor\log_2(3^V)\rfloor\), \(H=D+K(V)\). La
[comparación de los relojes](cruces/CodexBAvocetasCompararDosRelojesEnCualquierOrden.lean)
da un entero computable \(b(H)\), llamado `borde` en Lean. Para
\(\xi>b(H)\), [R2128](cruces/CodexBAvocetasLaPrimeraVisitaResuelveLaPreguntaDeLaIdentidad.lean) demuestra
\[
 \text{hay una regla única sobre }\xi+2^D3^V\mathbb N
 \ \Longleftrightarrow\
 \exists\,0<y<\xi,\ 0\le i\le H,\quad T^iy=T^D\xi .
\]
«Única» aquí significa que una sola basta. Una vez sobre ese borde,
la respuesta se conserva al sumar cualquier múltiplo del paso.

Para preguntar si una regla basta **desde algún índice**, tomar
\(\xi=x'+2^D3^V(b(H)+1)\). Una regla anterior se traslada hasta una
cola común y una posterior se compara allí por R2128.
[R2147](cruces/CodexBAvocetasUnaPruebaFinitaParaCualquierCola.lean) prueba la equivalencia y calcula
la respuesta en un booleano.

Si \(T^D\xi<\xi\), basta el reloj cero al destino. En otro caso,
[R2141](cruces/CodexBAvocetasElIntervaloPasaAlNucleo.lean) toma el reloj mínimo de cualquier
llegada desde abajo. Tras el primer paso no puede quedar por debajo
de \(\xi\), pues de lo contrario se acortaría. Por [R1592](cruces/CodexBAvocetasLosPrefijosNecesariosEnUnaEsquina.lean)
sus prefijos anteriores tienen multiplicador al menos uno. Con
\(A=2^i T^D\xi,\ p=w_i(y),\ B=3^p\), la fórmula afín da
\[
 B(2\xi-1)\le3A\le B(3(\xi-1)+p),\qquad
 By\le A,\qquad 3A\le B(3y+p).
\]
Por tanto basta ensayar \(y=\lfloor A/B\rfloor-j\) para
\(0\le j\le\lfloor p/3\rfloor\), con \(p\le i\le H\), y verificar
las trayectorias. Este límite cuenta enteros por par de relojes
y peso. No crece con el número de dígitos del origen.

## Por qué basta el árbol

Si la prueba del nodo da positivo, el coste es uno. En otro caso
[R2136](cruces/CodexBAvocetasQuitarDeUnaIdentidadElPasoCoprimoConTres.lean) y [R2138](cruces/CodexBAvocetasDosSubprogresionesSiempreDejanUnResto.lean)
obligan a que cada paso \(a\) de una regla sea múltiplo de tres.
El detalle es útil para descartar atajos. Llevar la regla a fecha
\(D\) prolongando las dos trayectorias. Con reloj rival prolongado
\(l\), pesos \(p=w_l(y)\), \(W=w_D(P(u))\), evaluar en \(q=0,2^l\)
fuerza
\[
                  3^pB=3^{W+V}2^l a.
\]
Si \(3\nmid a\), entonces \(a\mid B\). La nueva pendiente \(B/a\)
es divisible por \(2^l\), no supera el paso del nodo y casa las salidas
afines en todos los índices desde \(u\). Esto contradice la prueba
negativa del nodo.

Una regla con \(3\mid a\) sólo atiende un hijo. En el hijo \(r\)
los índices restantes son \((u-r)/3+(a/3)q\), con \(u\bmod3=r\).
El hijo empieza en \(x'+2^D3^V r\) y usa \(V+1\) tritos.
[R2145](cruces/CodexBAvocetasSepararUnCatalogoEnTresListas.lean) separa la lista y conserva su longitud
total. [R2146](cruces/CodexBAvocetasLaRecurrenciaExactaDelNumeroDeReglas.lean) hace la operación inversa. Así,
si no hay regla única eventual, el coste mínimo es la suma de
los tres mínimos. Si falta un hijo, falta toda la cubierta.

Cada nivel de una rama exige por lo menos dos reglas para los hermanos.
Una hoja de profundidad \(j\) exige al menos \(2j+1\) reglas en total.
Si se agota la profundidad permitida con un nodo pendiente, se devuelve
cero como señal de fallo. [R2148](cruces/CodexBAvocetasUnArbolFinitoParaUnNumeroDadoDeReglas.lean) prueba el
criterio para la función `coste` y la paridad de sus valores positivos.
Un árbol completo con \(i\) bifurcaciones ternarias tiene \(2i+1\) hojas.
El primer cierre de cada rama da el árbol mínimo. Sus clases son
canónicas aunque pueda haber varias fórmulas para una hoja.

## Equivalencia con un reloj uniforme

[R2149](cruces/CodexBAvocetasDosReglasPorNivelBastanParaAcotarLaProfundidad.lean) y [R2150](cruces/CodexBAvocetasUnPresupuestoDeReglasAcotaTodosLosRelojes.lean)
dan cotas en ambos sentidos. Para cualquier \(m\ge0\) son equivalentes

* toda clase del índice módulo \(3^m\) admite una regla en alguna cola,
* desde cierto índice, **cada** origen tiene visita de un menor
  a su destino \(T^D\) antes o a la hora \(H=D+K(U+m)\).

En la segunda condición se puede escoger un socio distinto para cada
entero, sin ninguna fórmula previa. Se aplica R2128 una vez en cada
clase sobre el borde. En el otro sentido cada clase cubierta da el
reloj indicado para todos sus miembros por encima del mismo borde.

En particular, con \(n\) reglas basta \(m=\lfloor(n-1)/2\rfloor\)
y ese \(H\) para los relojes. Si se conoce un reloj \(L\) al destino,
elegir cualquier \(m\) con \(H\ge L\). Bastan \(3^m\) reglas.
Todo encuentro anterior a \(D\) se prolonga hasta el destino sumando
\(D-d\) al reloj del socio, sin cambiar \(k-d\).

**Retener el inicio.** Si \(x\) supera todos los bordes de los
niveles \(0,\ldots,m\), cada hoja se puede tomar desde su primer
índice por R2128. El mismo árbol mínimo cubre entonces desde cero.
En general el árbol proporciona una cola con un umbral computable.
Si se pide un encuentro físico a fechas acotadas para el prefijo
omitido, éste se puede ensayar aparte. Con relojes arbitrarios, ese
prefijo requiere justificación propia.

**Reloj exacto al estrenar una regla.** Si el padre de un nodo
carece de regla en cualquier cola y un hijo ya la tiene, entonces
\[
 K(V+1)=K(V)+2 .
\]
En efecto, [R2134](cruces/CodexBAvocetasElPrimerPasoTrasElPresupuestoAunNoSirve.lean) excluye para los miembros
altos del nodo incluso el reloj \(D+K(V)+1\). El hijo aporta el
reloj \(D+K(V+1)\) como máximo. Al multiplicar por tres se ganan
a lo sumo dos bits. Por ello en todos los miembros del hijo sobre
los dos bordes el mínimo de \(k-d\) con \(d\le D\) es exactamente
\(K(V)+2\). [R2151](cruces/CodexBAvocetasElPrimerTritoQueCierraFijaLaDiferencia.lean) contiene la prueba.
Si \(K(V+1)=K(V)+1\), ninguno de los tres hijos puede cerrar
en ese paso. Se necesitan al menos nueve reglas para cubrir una
cola de un nodo fallido en tal nivel.

## Qué cambia al permitir que se elija la fórmula en cada punto

**Deducción escrita.** Vale la misma decisión para una lista de \(n\)
funciones afines reales en el índice original, cada una con fechas
fijas y aplicable dondequiera que dé un entero positivo menor y la
igualdad. Se permite elegir en cada punto de la cola cuál aplicar.

Prolongar cada par al destino. Una función usada infinitas veces
toma valores enteros en dos índices distintos, luego sus coeficientes
son racionales. En una subsucesión infinita los socios tienen el mismo
resto módulo \(2^l\). En ella la pendiente en el índice de la progresión
queda forzada a
\[
                        2^l 3^{W+U-p}.
\]
El conjunto de índices de integralidad es una sola clase módulo
\(3^{\max(0,p-W-U)}\), porque contiene un índice y ése es el denominador
reducido de la pendiente. Todos sus socios tienen el mismo resto
binario necesario. Sobre la clase, las dos salidas afines al destino
coinciden en dos puntos y por tanto idénticamente. La positividad y
la desigualdad estricta valen a partir de cierto punto por linealidad
y por valer infinitas veces. Queda una regla en el sentido inicial,
con fecha propia \(D\). Las funciones usadas finitas veces se descartan.
A la inversa, cada regla sobre su progresión da una función racional
del índice original. La formalización en Lean parte de listas de
subprogresiones con coeficientes naturales.

## Frontera abierta

Un árbol que nunca termina tiene, por el lema de König, una rama
infinita de nodos sin regla eventual. Es una sucesión compatible de
restos ternarios. Puede no representar un índice natural. Aun cuando
lo represente, los bordes cambian con la profundidad. Que ningún
catálogo finito baste puede coexistir con el éxito individual de
todos los enteros. El paso todavía pendiente es controlar tales
ramas, o admitir y justificar reglas de espera variable. Nada de
esto demuestra indecidibilidad de Collatz.
