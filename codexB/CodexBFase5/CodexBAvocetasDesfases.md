# Avocetas · Decidir un desfase sin fijar la profundidad

[Volver al resultado principal](CodexBAvocetas.md) · R718–737 ·
[Control independiente](evidencia/CodexBAvocetasDesfases.txt).

Con \(V_i=8+18i,\ N_p=V_i+18\cdot2^d p,\ 0\le i<2^d\), fijamos
cuatro naturales \(g,M,p,q\). El reloj temprano es \(j\), la profundidad
\(d=j+g\) y el desfase \(n=g+5\). Escribimos \(C=18\cdot 2^g\),
\(Y=T^j V_i,\ w=w_j(V_i)\). La prueba `Acierto` pide

\[
 T^{d+5}N_p=T^j N_q,\qquad M<Y,\qquad Y+M<C\,3^w .
\]

El margen \(M=0\) incluye todas las columnas de ese desfase. Para
\(M=2^{g+1}\), las dos desigualdades aseguran que fallan todas las
[ventanas finales de la pareja geométrica](CodexBAvocetasBordes.md),
por [R714](cruces/CodexBAvocetasLejosDeAmbosBordes.lean). En esta nota \(p,q\) son cualesquiera, en el orden indicado.

## Una decisión para las rachas y otra para un solo acierto

Pongamos \(B=n+1+\lfloor\log_2(2^n+M)\rfloor\). [R728](cruces/CodexBAvocetasDelBitAlTramo.lean) y [R729](cruces/CodexBAvocetasUnBloqueDecide.lean) prueban
la equivalencia de estas cuatro propiedades.

- Para cada longitud positiva, en **todo** \(j\) suficientemente grande
  existe un bloque de esa longitud de sufijos positivos consecutivos
  con acierto.
- En alguna fecha \(j\ge B+1\) existe un bloque así de longitud \(2^B\).
- Para algún \(w\ge B\) hay una unidad ternaria \(Y\) que satisface
  las dos desigualdades y
  \(T^n(Y+C3^w p)=Y+C3^w q\).
- El cálculo finito `bit g M p q` devuelve verdadero.

En cualquier bloque de \(2^B\) índices hay un viajero con al menos
\(B\) impares a los \(B+1\) pasos ([R727](cruces/CodexBAvocetasUnaColumnaDePesoAlto.lean)). Al revés, un testigo de
peso alto produce pesos arbitrariamente grandes en una progresión.
El levantamiento común de filas instala bloques tan largos como se
quiera. Fijada la longitud se obtienen en todas las fechas grandes.

La segunda pregunta es si existe **un** acierto en alguna fecha.
Su respuesta es la disyunción de seis casillas por \(j\bmod6\).
Cualquier acierto, incluso en el índice cero, enciende su casilla.
Las casillas dan exactamente la existencia de un sufijo positivo
en la fecha \(j\) desde el siguiente corte ([R734](cruces/CodexBAvocetasLaFechaDeUnaExcepcion.lean) y [R735](cruces/CodexBAvocetasSeisCasillas.lean)).

| Resultado de `bit` | Corte suficiente en \(j\) |
|---|---|
| Falso | \(4B+15\) |
| Verdadero | \(4(B+3^n)+15\) |

Por tanto cualquier aparición obliga a otras arbitrariamente tardías.
Cuando `bit` es falso hay además un catálogo finito exacto de todos
los pares \((w,Y)\) desde la fecha cero ([R737](cruces/CodexBAvocetasCatalogoDeDestinos.lean)). La
[ley del conteo](CodexBAvocetasConteo.md) explica cuándo existe una
lista finita de semillas que reconstruye los índices de cada aparición.

## Cómo calcular el bit sin recorrer pesos ilimitados

Tomemos \(r=(Y+C\lambda p)\bmod 2^n\), con \(\lambda=3^w\).
La palabra de \(n\) paridades está determinada por \(r\). Sean

\[
 S=3^{w_n(r)},\quad D=S-2^n,\quad
 R=2^n T^n r-Sr,\quad A=C(2^n q-Sp).
\]

En el residuo cero se usa \(T(0)=0\) para el cálculo auxiliar.
La igualdad que se busca equivale a \(DY=A\lambda-R\).
Como \(D\ne0\), sólo hay un candidato por escala y residuo.
Al cambiar \(\lambda\) en \(Dt\), \(Y\) cambia en \(At\).
La unidad módulo 3 se conserva porque \(3\mid C\), y la entrada
\(Y+C\lambda p\) cambia en \(C2^n(q-p)t\). Por [R719](cruces/CodexBAvocetasRestosDeUnaRecta.lean)–[R722](cruces/CodexBAvocetasCambioDeExponente.lean),
\(|R|+|D|M<3^B\). Para escalas al menos \(3^B\) el signo de cada
distancia estricta se conserva, incluso si se anula su pendiente.

Sea \(m=|D|\le3^n\). Las potencias de 3 módulo \(m\) son periódicas
desde el exponente \(n\), con período a lo sumo \(m\), también si
\(3\mid m\) ([R718](cruces/CodexBAvocetasRuedaDelPeso.lean)). Basta buscar un testigo en \(B\le w<B+3^n\).
Cualquier testigo allí se prolonga indefinidamente ([R723](cruces/CodexBAvocetasCicloDelDesfase.lean)).
Para cada uno de los \(2^n\) restos \(r\), [R724](cruces/CodexBAvocetasUnCandidato.lean)–[R726](cruces/CodexBAvocetasDecisionDeUnDesfase.lean) prueban a lo
sumo \(m\) estados, multiplicando el residuo \(u\) por 3 módulo \(m\)
desde \(u=3^B\bmod m\). Si \(U=3^B\), en lugar de construir potencias
gigantes sirve la escala

\[
 U+(m-U\bmod m)+u\quad\text{entre }U\text{ y }U+2m\text{, sin el extremo superior}.
\]

Se comprueban la divisibilidad, el residuo de la palabra, las dos
distancias, la unidad ternaria y la igualdad original en esa escala.
Son a lo sumo \(6^n\) candidatos para la parte alta.

Para \(w<B\) se recorren literalmente los pesos y los restos.
Con \(w\ge1\) toda unidad ternaria \(Y\) se instala desde una V de
índice positivo si \(j\ge4w+15\), partiendo de 19 pasos para un impar
y cuatro más por cada impar adicional ([R730](cruces/CodexBAvocetasUnImparEnDiecinueve.lean) y [R731](cruces/CodexBAvocetasCuatroPorImpar.lean)).
Con \(w=0\) hace falta \(2^{j\bmod6}Y\equiv8\bmod9\) y esto basta
desde \(j=6\) ([R732](cruces/CodexBAvocetasSeisFechasSinImpares.lean)). `casilla` combina el bit alto con los casos
bajos permitidos en la fase ([R733](cruces/CodexBAvocetasLaParteBaja.lean) y [R734](cruces/CodexBAvocetasLaFechaDeUnaExcepcion.lean)).

## Ejemplos y contraste

En \(g=M=0\), [R736](cruces/CodexBAvocetasCuatroVeredictos.lean) y [R737](cruces/CodexBAvocetasCatalogoDeDestinos.lean) comprueban dentro de Lean cuatro posibilidades.
Los bits se leen desde el resto 0 hasta el 5.

| \(p,q\) | Fases | ¿Rachas arbitrarias? | Catálogo si es finito |
|---|---|---|---|
| 2,3 | 000000 | No | Vacío |
| 13,11 | 110100 | No | \((0,1),(0,4),(0,8)\) |
| 14,37 | 111111 | No | \((1,53)\) |
| 0,1 | 111111 | Sí | Hay pesos sin cota |

Con \(M=2^{g+1}\) el control de Python recorre \(5\le n\le18\)
para las dos orientaciones de 2 y 3. Reconstruye los siguientes
testigos altos y verifica los relojes en las entradas originales.
Son ejemplos efectivos. La profundidad de reconstrucción puede ser
mucho mayor que la primera posible.

| \(n\) | \(p,q\) | \(r\) | Impares de la palabra | \(w\) | \(d\) |
|---|---|---|---|---|---|
| 9 | 2,3 | 71 | 6 | 28 | 131 |
| 10 | 3,2 | 9 | 6 | 64 | 276 |
| 17 | 2,3 | 351 | 11 | 460 | 1867 |
| 18 | 3,2 | 129 | 11 | 17863 | 71480 |
