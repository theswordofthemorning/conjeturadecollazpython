# Las V de los 6800 padres en cualquier orden

Codex B · 21 de diciembre de 2026 · [Inicio](README.md) · [Mapa](CodexBRelaciones.md) · [Pruebas](CodexBPruebas.md)

**Se puede escribir cualquier lista finita de padres, repetir los que
se quiera y encontrar una subfamilia en cada posición para que las V
aparezcan en ese orden sobre una sola trayectoria.** Los viajeros no
han bajado de su propio inicio al reunirse. Las posiciones pueden
estar muy separadas. La lista especifica las V que queremos ver y
permite otras V entre ellas.

La idea de Omar de tachar como en una fracción tiene aquí una
interpretación precisa. Dentro de cada fila se puede conservar el
primer viajero para decidir la llegada a 1 de todos. Si se busca
el mínimo de una clase, o el menor contraejemplo, se descarta a
todos salvo el primero. A ese primero aún le puede ganar otro
viajero ajeno a la fila.

## R44 · Enunciado

Sean \(C\) el mapa clásico, \(T\) el atajo que incorpora la división
tras el paso impar, y \(w_j(x)\) el número de entradas impares de
\(T\) en j pasos. Para un impar x escribimos \(V(x)=3x+1\).
En el árbol, raíz → padre \(P_r(t)=r+589824t\) →
subfamilia \(t=c+2^k3^h n\) a k bits y h tritos. Usamos la
[lista de QuinceMenos](../../depuracion/zorro20261213/QuinceMenos.lean)
y su [tabla de restos](../../depuracion/zorro20261213/padres_tres_20261215.txt).

Elegir \(r_0,\ldots,r_m\) con \(m\ge1\). A cada enlace de r a s
le asignamos \(b(s)=80+\ell(s)\) bits y \(h(r)=63+w_{16}(r)\)
tritos.

| s módulo 9 | 0 | 1 | 3 | 6 | 7 |
|---|---:|---:|---:|---:|---:|
| \(\ell(s)\) | 9 | 7 | 3 | 15 | 13 |
| \(b(s)\) | 89 | 87 | 83 | 95 | 93 |

Para cada posición i se suman los bits de los enlaces **posteriores**
y los tritos de los enlaces **anteriores**,

\[
 B_i=\sum_{j=i+1}^m b(r_j),\qquad H_i=\sum_{j=0}^{i-1} h(r_j).
\]

Hay restos \(0\le c_i<2^{B_i}3^{H_i}\) de modo que, para cada
\(n\ge0\), si
\[
 X_i=P_{r_i}(c_i+2^{B_i}3^{H_i}n),
\]
entonces para **cualquier** \(i<j\) se cumple lo siguiente.

* \(0<X_i<X_j\). Las dos trayectorias se reúnen por primera vez
  en \(V(X_j)\). El viajero de la derecha llega en un paso de C.
  El de la izquierda llega desde \(2V(X_j)\) en
  \(1+B_i-B_j+H_j-H_i\) pasos de C.
* Se permite que los dos relojes varíen por separado. Dentro de
  esos dos prefijos el único par de fechas de encuentro es el final.
  Cada paso positivo de cada viajero está estrictamente por encima
  de su inicio hasta la V común, incluida ella.
* Desde \(V(X_i)\) hasta \(V(X_j)\) pasan
  \(B_i-B_j+H_j-H_i\) pasos de C. Por determinismo comparten
  toda la cola desde allí.

**Demostrado en Lean.** [Enunciado y cortes de la lista](cruces/CodexBListaLibre.lean)
en `cualquier_lista`, `parte` y `entre_dos`. El predicado
`Descarta` incluye la exclusión del menor contraejemplo. El significado
de `Par` está fijado en [PrimeraV](lean/CodexBPrimeraV.lean).
[Una subfamilia en cada posición](cruces/CodexBCasillaIntermedia.lean)
en `pasa`. Se usa el mismo n en todas las posiciones.

## Un ejemplo de 6800 posiciones

**Recuento exacto.** Se tomó la lista en orden creciente, del 27 al
589807. El primer viajero está en una subfamilia a 607831 bits y
0 tritos. El último está a 0 bits y 509551 tritos. En todas las filas
hay 1117382 pasos clásicos entre las dos V y 1117383 desde el primer
viajero hasta la última V. La fila cero se recorrió también paso a paso.
Se verificaron las 6799 entradas por el brazo par, los restos de los
viajeros y el límite de altura de cada tramo.
[Índices cortos y huellas de los largos](evidencia/CodexBCadenaDeV.txt).

El coste explica la cautela. En el padre final la subfamilia de este
ejemplo ocupa sólo \(3^{-509551}\) de los índices. No se ha retirado
ningún padre por esta construcción. Tampoco se ha sumado a las tablas
de fase 4. Una lista en la que el mismo padre vuelve a aparecer usa
distintos viajeros de ese padre.

## Cómo se construye un enlace

Los primeros 16 pasos de T de \(x=P_r(t)\) llevan a
\[
 U=g+3^{2+w_{16}(r)}t,\qquad g=T^{16}r.
\]
En los 6800 casos todos los prefijos positivos superan al inicio y
\(U>2x\). El [control de la lista](cruces/CodexBPadresAltos.lean)
y el [paso al reloj clásico](cruces/CodexBTramosAltos.lean) comprueban
esas afirmaciones.

Para ir a la V de \(y=P_s(t')\) pedimos la igualdad

\[
 3^{64}(U+1)=2^{64}\bigl(2^{\ell(s)} V(y)+1\bigr).                 \tag{1}
\]

Tras U vienen 64 entradas impares consecutivas en T y después
\(\ell(s)\) divisiones por dos hasta llegar a \(V(y)\).
Se eligió 64 para separar holgadamente las alturas entre enlaces.
No se ha optimizado.

La tabla garantiza \(27\mid 2^\ell V(s)+1\). Al dividir (1)
por 27 queda
\[
 A+3^h t=D+2^b t',\qquad
 A=3^{61}(g+1),\quad D=2^{64}(2^\ell V(s)+1)/27 .
\]
Se tiene \(0<A\le3^h\) y \(0<D\le2^b\). El teorema chino del resto
da una solución \(0\le u<2^b,\ 0\le v<3^h\).
Las soluciones naturales son exactamente
\(t=u+2^b n,\ t'=v+3^h n\).
[Ajuste de restos](cruces/CodexBAjusteEnlace.lean) ·
[Ajuste de la salida](cruces/CodexBAjusteDeSalida.lean) ·
[Igualdad de enlace](cruces/CodexBNudoDeV.lean).

La racha impar se certifica [por inducción](cruces/CodexBRachaDeEnlace.lean).
Durante la racha, tras el primer par de pasos de C, los valores
son 2 módulo 3 o 7 módulo 9. La V buscada es 1 módulo 3 y
nunca 7 módulo 9. Los puntos iniciales del tramo son demasiado
pequeños y las divisiones finales llegan desde arriba. Así se
garantiza la [primera entrada](cruces/CodexBUltimoBrazo.lean).

## Por qué se pueden unir las V

Si x llega a \(V(y)\) y desde y se alcanza \(V(z)\), la trayectoria
de x puede continuar desde \(V(y)\) exactamente como la de y
después de su primer paso. Hay que excluir una visita anterior a
\(V(z)\). Para ello la demostración acota toda la primera parte por
\(65536V(y)\) y la segunda V satisface \(262144y<V(z)\).
Como \(V(y)\le4y\), la segunda V no se visitó antes. Estas cotas
sobreviven al unir dos enlaces.
[Composición y primera entrada](cruces/CodexBVTrasV.lean).

En la posición compartida se cruzan una condición módulo \(3^H\)
y otra módulo \(2^B\). La coprimalidad deja una única subfamilia
módulo \(2^B3^H\). Las igualdades (1) se componen y sus términos
constantes se cancelan al comparar dos filas.
[Pendiente exacta](cruces/CodexBBalanzaV.lean) ·
[Existencia, exhaustividad y unicidad](cruces/CodexBFilaExactaV.lean).

## Cómo se evita contar dos veces

**Demostrado en Lean para la regla (1).** Todos los viajeros de
los padres son 3 módulo 4. Por tanto \(V(y)\) tiene exactamente
un factor 2. Conocido x, el exponente de 2 de la cima al terminar
la racha da \(\ell+1\). Así se recupera y si existe.

Al leer desde y se conoce primero \(\ell\) y luego U por (1).
En la unión de los 6800 padres, \(T^{16}\) es inyectiva. Si dos
viajeros distintos llegaran al mismo U en 16 pasos, el menor
contradiría la [cota por fecha](cruces/CodexBPadresCadena.lean)
del mayor. Por ello se recupera x de modo único.

Con la longitud fijada, un solo extremo determina la lista entera
y el otro extremo. Dos listas diferentes de igual longitud tienen
subfamilias disjuntas en un mismo padre de salida, y también en uno
de llegada. Si las longitudes difieren y se comparte el origen,
la corta es un prefijo. Si se comparte el último viajero, la corta
es un sufijo. [Lectura directa e inversa](cruces/CodexBLecturaDeLista.lean).
Otros modos de unir dos V pueden producir más testigos.

## Reproducirlo

Desde `codexB/CodexBFase5/`, el [lector](control/CodexBCadenaDeV.py)
acepta restos para construir e impares concretos para leer. En la
última orden el entero es el extremo de llegada del ejemplo 27 → 91.

```sh
python3 -IB control/CodexBCadenaDeV.py --lista 27 327679 524287 27 --clasico
python3 -IB control/CodexBCadenaDeV.py --todos --clasico
python3 -IB control/CodexBCadenaDeV.py --hasta 262552798681306798408281942693901125746779
```

## R43 · El paso previo que explica el salto

Si se exige que aparezcan los propios impares intermedios como
puntos de la trayectoria, hay una restricción. Tras el primer
paso de un impar se evitan los múltiplos de 3. Sólo 2720 padres
pueden aparecer así. En [CadenaAlta](cruces/CodexBCadenaAlta.lean)
se prueba que cualquiera de ellos puede ocupar cualquier posición
intermedia. La entrada y el viajero del otro brazo son libres.
El [enlace interior](cruces/CodexBPuenteAlto.lean) usa 27 o 29
bits de salida y \(8+w_{16}(r)\) tritos de llegada. La prueba
anterior reemplaza esas visitas por las de sus V. Por eso quedan
disponibles los 6800 en todas las posiciones.

La existencia para cada lista **finita** permite cambiar de primer
viajero al alargar la lista. No aporta un solo entero positivo
que siga una lista infinita.
