# Avocetas · El conteo y la reconstrucción por inserciones

[Volver al resultado principal](CodexBAvocetas.md) · R738–763.
Se fijan \(g,M,p,q\) y el [desfase \(n=g+5\)](CodexBAvocetasDesfases.md).
La variable \(J\) denota la fecha temprana en \(V_i=8+18i\).
Contamos una vez cada \(0\le i<2^{J+g}\) con acierto, incluido el cero.
El primer paso de la V es siempre par. Para \(J=j+1\) basta trabajar
con \(j\) pasos desde \(X_i=4+9i\). La fecha \(J=0\) se decide aparte.

## Dos posibilidades y un criterio finito

- Si `bit` es falso, la lista de los pares admisibles \((w,y)\)
  tiene peso máximo \(W<B\), tomando cero para la lista vacía.
  Para cada fase de \(J\ge1\) módulo \(P_W=6\cdot3^W\), la cantidad de
  aciertos es un polinomio en el número de vueltas. Bastan los primeros
  \(W+1\) períodos para determinarla. El grado es exactamente \(W\)
  si \(W>0\). Si \(W=0\) el conteo es constante en cada fase.
- Si `bit` es verdadero, escribiendo \(H=8(B+2\cdot3^n)+19\), hay
  al menos \(2^t\) aciertos para todo \(J\ge H+8t\).
  Ninguna lista finita de semillas con las inserciones de abajo basta
  para obtenerlos todos.

El primer caso admite una cota simple \(A J^W\), con \(A\) el número
de pares distintos de la lista y \(J\ge1\). En el segundo, la progresión
de pesos admisibles de [R723](cruces/CodexBAvocetasCicloDelDesfase.lean) permite elegir uno de al menos \(t+1\)
sin alejarse demasiado de \(t\). Por [R746](cruces/CodexBAvocetasDosRamasPorOchoPasos.lean) se tienen dos elecciones
de antecedentes por cada ocho pasos adicionales. [R747](cruces/CodexBAvocetasMuchasEnCadaFecha.lean)–[R749](cruces/CodexBAvocetasLaCifraQueDecide.lean) prueban
el crecimiento, la separación y hasta una sola fecha suficiente para
distinguir ambos casos. Esa última cota teórica es muy grande. Para
calcular conviene la decisión por residuos de [R726](cruces/CodexBAvocetasDecisionDeUnDesfase.lean).

## De dónde sale la ley de conteo

Sea \(F(j,w,y)\) la cantidad de índices \(i\ge0\) con \(T^jX_i=y\)
y \(w_j(X_i)=w\). Por [R738](cruces/CodexBAvocetasCuentaDeUnaFibra.lean) y [R739](cruces/CodexBAvocetasDosSumandos.lean)

\[
\begin{aligned}
 F(0,w,y)&=[w=0,\ y\equiv4\bmod9],\\
 F(j+1,w,y)&=F(j,w,2y)
 +[w>0,\ y\equiv2\bmod3]F(j,w-1,(2y-1)/3).
\end{aligned}
\]

El segundo sumando se omite cuando falla la condición. La última
paridad separa los dos conjuntos sin multiplicidad. La cantidad sólo
depende de \(y\bmod (9\cdot3^w)\). Para \(w\le W\) se cumple
\(2^{P_W}\equiv1\bmod (9\cdot3^w)\). Tras una vuelta completa, el
sumando de sólo pares devuelve el conteo original. Todos los demás
tienen peso menor. Al sumar las diferencias por Pascal, [R740](cruces/CodexBAvocetasPeriodoDeUnDestino.lean)–[R743](cruces/CodexBAvocetasCadaPesoEsUnCuasipolinomio.lean)
obtienen para cada \(j,y\)

\[
 F(j+tP_W,w,y)=\sum_{\ell=0}^{w} c_\ell {t\choose\ell},
 \qquad c_\ell\in\mathbb N .
\]

Los pares distintos de la lista corresponden a conjuntos disjuntos.
La desigualdad del borde derecho garantiza que cada índice cabe
en el tablero. [R744](cruces/CodexBAvocetasLasFibrasDelCatalogo.lean) y [R745](cruces/CodexBAvocetasConteoDeLasExcepciones.lean) suman estas leyes desde \(J=1\).

Si \(3\nmid y,\ w\ge1\), para \(\Delta_P f(j)=f(j+P)-f(j)\)
se tiene la identidad exacta

\[
 \Delta_{P_w}^{\,w} F(j,w,y)=P_w^{\,w-1}.
\]

En peso uno, cada 18 fechas se añade un origen. En la inducción,
entre seis posiciones de la inversa par hay dos que permiten una
inversa impar cuyo resultado sigue siendo unidad ternaria. Esto da
el factor \(P_W/3\) por cada peso adicional cuando se usa un período
común ([R750](cruces/CodexBAvocetasUnaMasEnDieciocho.lean)–[R753](cruces/CodexBAvocetasLaDiferenciaSuperior.lean)). Los pesos menores desaparecen en la diferencia
de orden \(W\). Si \(W>0\) y hay \(a_W\) destinos de peso máximo,
la diferencia del total es \(a_W P_W^{W-1}\) en cada fase
([R754](cruces/CodexBAvocetasQuePesosDesaparecen.lean) y [R755](cruces/CodexBAvocetasGradoExactoDelCatalogo.lean)).

## Cómo recuperar índices, además de cantidades

En una fecha \(0\le t\le j\) de la base \(X_i\) se observan
\(u=w_t(X_i)\) y \(z=T^t X_i\). Con \(P_u=6\cdot3^u\) se toma

\[
 i'=i+2^t z\,\frac{2^{P_u}-1}{9\cdot3^u},\qquad j'=j+P_u .
\]

El cociente es entero. Las paridades anteriores a \(t\) se mantienen.
En la fecha \(t\) el nuevo valor es \(2^{P_u}z\). Sigue un bloque
de \(P_u\) divisiones por 2 y desde ahí se recuperan exactamente los
valores previos. El peso y el destino final quedan intactos ([R756](cruces/CodexBAvocetasInsertarPares.lean)).

Para recortar un bloque de ese tamaño se resta el mismo incremento,
usando el valor al final del bloque. La cota
\(T^t x<3^u(\lfloor x/2^t\rfloor+1)\) permite demostrar que el índice
reducido sigue siendo natural. [R757](cruces/CodexBAvocetasReconstruirLaCola.lean)–[R760](cruces/CodexBAvocetasLasOperacionesDelCatalogo.lean) prueban la inversión exacta
y la composición de inserciones.

Si hay a lo sumo \(W\) impares y \(j\ge\sum_{u=0}^W P_u=3^{W+2}-3\),
alguno de los tramos pares admite un recorte. De lo contrario, para
peso \(w\) se tendrían a lo sumo \(w+\sum_{u=0}^w(P_u-1)\) pasos.
Repetir el recorte acaba en una semilla con fecha real
\(1\le J\le3^{W+2}-3\). [R761](cruces/CodexBAvocetasTodoVieneDeUnaSemilla.lean) y [R762](cruces/CodexBAvocetasTodasLasExcepcionesPorInsercion.lean) demuestran que se recuperan
todos y sólo los aciertos en fechas positivas. No se exige unicidad
del orden de las inserciones.

Por [R763](cruces/CodexBAvocetasCuandoBastaUnaLista.lean) la existencia de alguna lista finita bajo esta regla es
equivalente a `bit` falso. Cuando hay pesos arbitrariamente altos,
las inserciones conservan el peso y por eso ninguna lista finita
puede cubrirlos. En el caso de [cuatro prefijos](CodexBAvocetasSemillas.md)
conocidas al principio. [Las nueve firmas adicionales](CodexBAvocetasDoce.md)
hacen que el conteo pase a grado cuatro por fases.
