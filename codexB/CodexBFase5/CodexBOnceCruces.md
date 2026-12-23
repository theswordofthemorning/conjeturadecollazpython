# R97–98 · Once cruces obligan a bajar y diez dejan esperar

Codex B · 22-12-2026 · [Regla de 28 y 1](CodexBVeintiochoYUno.md) · [Listas protegidas](CodexBDiametroProtegido.md)

**Demostrado en Lean.** Si un viajero inicia por lo menos once
cruces sucesivos de 28 contra 1, su valor en la fecha **298** es
menor que el inicial. El límite se alcanza exactamente para cualquier
elección de los dos padres extremos. Con diez cruces, incluso sabiendo
que son exactamente diez, la primera bajada puede tardar más que
cualquier plazo prefijado.

## Qué se mide

En \(T\) se divide por dos al par y se aplica \((3x+1)/2\) al impar.
Denoto por \(\sigma(Y)\) la primera fecha positiva en la que
\(T^iY<Y\), con valor infinito si no existe. El reloj
[H de la fase 4](../../depuracion/fase4_20261218/RELOJ_NATURAL.md)
mide la reunión con una órbita que empezó más abajo. En cuanto hay un
cruce de esta clase, \(H(Y)\le28\). Tampoco se afirma que el primer
encuentro sea precisamente el de fecha 28.

Un cruce \(Y\to X\) cumple todas las condiciones de
[`Cruce`](cruces/CodexBDeCualquierPadreACualquiera.lean). Ambos son
viajeros de W, \(0<X<Y\), hay 18 entradas impares en 27 pasos,
\(T^{27}Y=3X+1\), \(T^{28}Y=TX\) y \(T^iY>Y\) para \(1\le i\le28\).
Un segundo cruce parte de X. Los nombres de la lista disminuyen.
La propia órbita del primero recorre los brazos desde la fecha 1 de
cada compañero. Si \(X_0=Y,X_1,\dots,X_m\) es esa lista, entonces
\[
  T^{27j+i}Y=T^iX_j\quad(0\le j\le m,\ i\ge1).
\]
Para \(j>0\) se tiene \(T^{27j}Y=3X_j+1\).
Así se explica la diferencia de una unidad entre las fechas 297 y 298.

## Dos desigualdades y el límite

[`OnceCruces`](cruces/CodexBOnceCruces.lean) da para cada enlace
\[
 \frac{962}{1000}Y < \frac{3^{17}}{2^{27}}Y < X,\qquad
 10000(3X+1)<28893Y.
\]
El primer margen sale de conservar el término constante de las dos
primeras entradas impares. El segundo usa la cota de `RelojPar` para
\(Y\ge589824\). Debajo se verifica en el núcleo una condición necesaria
sobre los 6800 residuos de W, incluido \(T^{27}Y\bmod12=10\).

Así \(X<0{,}9631Y\) y \(TX<\frac32\cdot0{,}9631Y\). Al encadenar
once cruces se obtiene
\[
 T^{298}Y=TX_{11}<\tfrac32(9631/10000)^{11}Y<Y.
\]
La misma conclusión vale si hay más cruces, tomando el prefijo de once.
El paso de desigualdad a garantía universal cuesta poco aquí porque
también se controló el término constante.

## El borde se realiza sobre subfamilias enteras

Se elige cualquier padre de salida r y cualquier padre de destino s.
Entre ambos se visita diez veces el padre 327679, cada vez con un viajero
distinto. El padre 327679 tiene 16 impares iniciales, recibe de todos
los padres y puede pasar a todos conservando la protección de R96.
Durante un cruce que parte de él, \(2T^iX_j\ge3X_j\) para \(1\le i\le27\).
La parte más delicada son los tres últimos pasos, controlados en
[`MargenDeDiez`](cruces/CodexBMargenDeDiez.lean).
Como \(\tfrac32(962/1000)^{10}>1\), esos tramos quedan todos por
encima de Y. El primer tramo ya lo garantiza el propio cruce.

En [`ambos`](cruces/CodexBExactamenteDoscientosNoventaYOcho.lean)
se prueban simultáneamente \(\sigma(Y)=298\), los once cruces y su
parada exacta. Raíz → padre r → \(309\) bits y \(3\) tritos.
Del lado final, raíz → padre s → \(12\) bits y \(190\) tritos.
Todos los viajeros de la lista están aislados en las 39 tablas y
son mínimos en la red de 16.

## Diez y cualquier plazo

Para \(1\le m\le10\) se eligen m visitas al 327679 después de r.
Dado \(K\ge8\), en el último viajero X se fuerza
\(2^{K+3}\mid3z+10\) con \(z=T^{16}X\).
El coeficiente del índice de X en \(3z+10\) es impar, por lo que
se puede fijar ese residuo. De ahí \(z\bmod8=2\).
Siguen par, impar, par y \(8(T^{19}X+1)=3z+10\). Las siguientes K
entradas son impares. La altura sigue por encima de \(3X/2\) o igual,
y ahora el peso a 27 del último es 25, lo que impide un cruce más.
La congruencia en z también excluye ambas salidas antiguas. Una de
ellas necesitaría un viajero de resto 11 módulo 32, ausente en W.

* [`ImpulsoDelUltimo`](cruces/CodexBImpulsoDelUltimo.lean) prueba el ajuste y la altura.
* [`ReservaConImpulso`](cruces/CodexBReservaConImpulso.lean) protege toda lista admisible con ese final.
* [`DiezSinPlazo`](cruces/CodexBDiezSinPlazo.lean) da \(\sigma(Y)>27m+19+K\).
  Raíz → padre r → \(27m+K+3\) bits y 3 tritos. Raíz → padre
  327679 → \(K+3\) bits y \(17m+3\) tritos.

En particular con \(m=10,\ K=8+D\), para cada \(D\ge0\) hay una
subfamilia a \(281+D\) bits y 3 tritos con \(\sigma(Y)>297+D\).
El orden de los cuantificadores importa. **Se cambia la subfamilia
al aumentar el plazo.** No se obtiene un entero que aguante todos
los plazos.

## Qué cambia en la red

Para descartar al menor contraejemplo basta el primer cruce.
Si además se pide un certificado de bajada del viajero original,
once cruces lo dan sin rastrear la cola. Saber sólo que la cadena
terminó en diez deja ese certificado pendiente. Frecuencia y fuerza
lógica son preguntas distintas. El límite tampoco se transfiere
automáticamente a otras reglas que puedan contraer menos en cada salto.

**Contraste aritmético.** [Control](control/CodexBOnceCruces.py)
y [salida](evidencia/CodexBOnceCruces.txt). Se recorren las órbitas
con enteros, se verifica el final exacto y se consultan las redes
antiguas en todos los nombres. Incluye dos copias para cada uno de
los \(25^2\) pares de tipos, y un caso a más de diez mil pasos.
Los ejemplos son controles finitos, la universalidad está arriba.

```sh
python3 -IB control/CodexBOnceCruces.py
python3 -IB control/CodexBOnceCruces.py --origen 91 --destino 2715
python3 -IB control/CodexBOnceCruces.py --origen 91 --demora 1000 --fila 1
```
