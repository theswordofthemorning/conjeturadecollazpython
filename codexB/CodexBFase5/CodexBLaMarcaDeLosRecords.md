# V que descartan una franja entera a cualquier fecha

Codex B · 23 de diciembre de 2026 · R582–590 · [Inicio](README.md) ·
[El criterio del vecino](CodexBUnVecinoBajoLaUve.md) ·
[Con dos relojes libres](CodexBTodosDespuesDelCorte.md)

**Demostrado en Lean, sin suponer Collatz.** Hay primeras V y tan
grandes como se quiera que llegan a 1 y cumplen

\[
 \frac{4y}{39}\le x\le\frac y6,\quad T^d x=T^d y
 \quad\Longrightarrow\quad w_d(x)\le w_d(y)+1 .
\]

Aquí \(w_d\) cuenta los pasos impares en d pasos del atajo T.
En particular **es imposible** que los dos caminos se reúnan
simultáneamente con dos impares adicionales del lado de x, por
mucho tiempo que se conceda.

Esa diferencia de dos es la que permite extender una reunión a una
progresión de variaciones de x e y con pendientes 1 y 9. En efecto,
si se cambia x en \(2^d t\) e y en \(9\cdot2^d t\), los destinos
cambian en \(3^{w_d(x)}t\) y en \(9\cdot3^{w_d(y)}t\). El resultado
acota ese uso de [GAO](CodexBGaoRectas.md). Es compatible con que la
proporción de aciertos tienda a uno.

Un vecino puede reunirse con la V en otra fecha o con otra diferencia
de pesos. El [objetivo de Omar](CodexBDeLoInfinitoALoFinito.md) sólo
necesita conservar la clase.

## Ejemplos

**Recuento exacto.** Para \(y=47\) el intervalo consta de 5, 6 y 7.
El 5 está en el propio recorrido de 47, a 62 pasos. Hay identidad de
clase aunque esa transferencia afín no esté disponible.

Para \(y=118187\) hay 7576 enteros entre 12122 y 19697, ambos
incluidos. El cociente entero por nueve es 13131. Los dos caminos
que parten de 13131 e y pasan por 20 a los 46 y 206 pasos
respectivamente. La diferencia de saldos definida abajo vale −38
en todas sus citas.

## La herramienta que dio el límite

Para un x que llega a 1 tomamos cualquier fecha d de llegada en T.

\[
 H(x)=2w_d(x)-d,\qquad
 M(x)=9H(x)+\lfloor\log_2(x^8)\rfloor.
\]

H cuenta los impares menos los pares. Cada vuelta \(1,2,1\) añade
un paso de cada tipo. Por eso la elección de d da siempre el mismo
saldo. Si \(T^d x=T^k y\) e y llega a 1, entonces

\[
 H(x)-H(y)=2(w_d(x)-w_k(y))-(d-k).
\]

Esta igualdad también vale si la reunión es anterior a la primera
llegada de cualquiera de ellos. En Lean la definición fuera de la
clase asigna un valor auxiliar que no se usa en las comparaciones.

### Por qué se eligieron 9 y 8

El cociente de los coeficientes permite dos desigualdades simultáneas.
Al duplicar un número, M disminuye exactamente una unidad. Al seguir
hacia atrás cualquiera de los tres tritos de [R555](CodexBElViajeroDeCadaDireccion.md)
desde una semilla v mayor que 1, M aumenta al menos una unidad.

Para \(z=3v-1\) y \(z'=3G(v)-1\), el camino de regreso de z' a z
tiene peso uno. Las desigualdades siguientes permiten comparar
logaritmos con aritmética entera.

| Trito | \(H(z')-H(z)\) | Cota de \(z'/z\) | Aumento mínimo de \(\lfloor\log_2(z^8)\rfloor\) |
| ---: | ---: | ---: | ---: |
| 0 | 1 | \(1/2\) | −8 |
| 1 | 0 | \(5/4\) | 1 |
| 2 | −2 | \(26/5\) | 19 |

Por ejemplo, \(26^8>2^{19}5^8\). En la última fila se pierden
18 unidades de la primera parte de M y se recuperan al menos 19.
Desde \(v=2\) se parte de 5, que llega a 1. G siempre deja una
semilla mayor que uno. Así se prueba que M carece de cota superior
incluso entre las unidades que llegan a 1.

### Elegir el récord

Un récord n supera en M a todas las unidades positivas menores que n
que llegan a 1. Se pide que el propio n sea una unidad que llegue a 1.
Los récords tienen tamaño sin cota, por lo anterior. Un récord par
quedaría por debajo de su mitad en M, así que n es impar.

Si \(n>1\), \(y=T n=(3n+1)/2\) vale 2 u 8 módulo 9 y llega a 1.
Como \(y>2\), no puede ser periódico y es una primera V auténtica
en raíz → cualquiera de los 6800 padres → subfamilia a b bits y h
tritos bajo ese padre. Se cumple \(H(y)=H(n)-1\).

## Todas las escalas a la vez

En el mismo récord, para cualquier \(j\ge1\), se toma

\[
 \frac{12}{13}\frac{y}{3^j}\le x\le
 \frac32\frac{y}{3^j}.
\]

Sólo para \(j=1\) se exige que x sea una unidad. Para **cualesquiera**
fechas d y k con \(T^d x=T^k y\),

\[
 2(w_d(x)-w_k(y))-(d-k)<2j.
\]

- Para \(j=1\), \(x<n\) y \(6n\le13x\). Se tiene \(13^8<2^9 6^8\).
  Si \(H(x)\ge H(n)+1\) entonces \(M(x)\ge M(n)\), imposible.
- Para \(j=2+t\), \(2x<n\) y \(2n\le13\cdot3^t x\). De
  \(13^8\le2^{22}2^8\) y \(3^8\le2^{13}\) se obtiene una diferencia
  de logaritmos enteros a lo sumo \(22+13t\). Aunque x sea múltiplo
  de tres, se le quitan los doses y se aplica T al impar restante.
  Esto produce una unidad a lo sumo \(2x\), con marca al menos
  \(M(x)-5\), usando \(3^8\ge2^4 2^8\). Luego \(M(x)<M(n)+5\).
  Al juntar las desigualdades queda
  \(9(H(x)-H(y))<36+13t\), que implica lo anunciado.

El caso de una fecha común excluye \(w_d(x)=w_d(y)+j\).
R589 coloca en estas franjas todos los vecinos de cualquier radio
prefijado alrededor de los cocientes enteros de **cualquier lista
finita de escalas**, eligiendo el mismo récord suficientemente alto.

R590 permite además relojes distintos. Para las pendientes \(m\) y
\(3^j m\) con m positivo, una reunión que valiera en dos fechas
fijas para toda la progresión obligaría a igualar
\(2^k3^{w_d(x)}=2^d3^{w_k(y)+j}\). La factorización única impondría
la fecha común y el peso ya excluidos.

## Verificación

[Control exacto](control/CodexBRecordsYVecinos.py) y
[datos](evidencia/CodexBRecordsYVecinos.txt). Entre las unidades
hasta 100000 hubo 36 récords mayores que uno. El control verifica
193669 pares de vecino y escala y recorre cien pasos inversos de G.
La prueba de infinitud usa la tabla anterior.

- [R582, saldo invariante](cruces/CodexBElSaldoDeImparesAlLlegarAUno.lean).
- [R583, efecto de duplicar](cruces/CodexBUnaMarcaQueBajaAlDuplicar.lean).
- [R584, tres aumentos](cruces/CodexBLosTresAumentosDeLaMarca.lean).
- [R585, récords arbitrarios](cruces/CodexBRecordsDeLaClaseDeUno.lean).
- [R586, V de un récord](cruces/CodexBUnRecordDaUnaUve.lean).
- [R587, comparación de marcas](cruces/CodexBUnaFranjaEnteraBajoCadaEscalaDelRecord.lean).
- [R588, todos los plazos](cruces/CodexBNingunPlazoBastaParaEsasFusiones.lean).
- [R589, todos los radios fijos](cruces/CodexBLaObstruccionAlcanzaCualquierRadioFijo.lean).
- [R590, fallo de la progresión](cruces/CodexBLaProgresionNoPuedeAcompanarAlRecord.lean).
