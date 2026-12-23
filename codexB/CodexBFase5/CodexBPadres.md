# Leonas y Perdices · Separación de alturas en los 6800 padres

[Inicio](README.md) · [Ejemplo directo en 524287](CodexBLejos.md) ·
[Costes por altura](CodexBTecho.md) · [Vueltas en cualquier clase](CodexBVueltas.md)

## Enunciado con los cuantificadores

Elegir cualquier entero \(M\ge0\). En **cada padre**
\(P_r(t)=r+589824t\) hay una subfamilia infinita y una fecha i
del socio, ambas fijas, tales que para todo miembro x de esa subfamilia
se cumplen simultáneamente los siguientes hechos. Escribir
\(C=65536+8M\).

1. El primer encuentro con un positivo menor se da en la primera fecha
   permitida \(h=0\) si \(r\equiv1\bmod3\) y \(h=1\) si \(3\mid r\).
   Hay un \(0<y<x\) con \(T^i y=T^h x\).
2. Todo socio menor que alcance ese destino debe superar \(Cx\) por
   el camino. Para cualquier otra reunión con un menor, sea cual sea
   la pareja de relojes, al menos una de las dos rutas debe superar
   \(Cx\) antes o al reunirse. El propio x tiene salida por encima de
   ese techo y sigue activo allí.
3. Escribir \(F(m)=G(n)=x\). Se tiene \(m=x\) para \(h=0\) y
   \(m=3x+1\) para \(h=1\). Entonces \(n>Mm\).
4. Una vez fijados la subfamilia y el reloj i, **cada clase de reunión
   existente** contiene infinitos miembros de esa subfamilia que dan
   vueltas finitas bajo L. En particular los hay que llegan a 1.
   Los testigos de este punto pueden variar con la clase.

El techo se fijó antes de elegir x. El enunciado no dice que un mismo
miembro siga activo para todo techo. De hecho se garantiza un encuentro
explícito para cada miembro, en una misma fecha de visitante.

## Alcance de la evidencia

**Demostrado en Lean.** La implicación desde la reserva de un
representante, la construcción de la subfamilia, la exclusión de todos
los encuentros bajo el techo y la elección posterior de la clase.
[`progresion`, `todos`, `dos_caminos` y `todo_socio`](lean/CodexBPadresCaja.lean)
y [`separado_en_cada_clase`](lean/CodexBProgresionesL.lean).
En 65535 se dispone además de la [reserva completa en Lean](../../depuracion/fase4_20261218/lean/PadrePar.lean).
La prueba de [524287](CodexBLejos.md) es independiente.

**Recuento exacto de fase 4 reproducido.** La reserva para toda la lista
se toma de [F4-118 y F4-125](../../depuracion/fase4_20261218/REPRESENTANTES.md).
Se ejecutaron de nuevo [dos recorridos](../../depuracion/fase4_20261218/control/comprobarReserva.sh),
Python y C++, y se cotejaron las tablas.
[Control de B](control/CodexBPadres.py) · [Resultados y huellas](evidencia/CodexBPadres.txt).
El control de B comprueba también el orden de los 6800 residuos, sus
representantes, pesos, intervalos y las dos congruencias de la visita
con K y s pequeños. En esa prueba pequeña solo se ejercitan la visita
y el levantamiento. La altura arbitraria se obtiene en la demostración.
La lista completa de reservas no se ha certificado en el núcleo de Lean.

| Padre | Primera fecha del origen | Padres en la lista |
|---|---:|---:|
| \(r\equiv1\bmod6\) | 0 | 2720 |
| \(r\equiv3\bmod6\) | 1 | 4080 |

## Del representante al techo

Tomar el representante de [la tabla](../../depuracion/fase4_20261218/evidencia/118.csv)
\(a=r+589824t_0\), \(Y=T^{16}a\), \(W=w_{16}(a)\ge11\).
La reserva considera las bandas
\[
    I_e(U)=[3^e(U+1)-2^e,\ 3^e(U+1)).
\]
Para todo \(z>0\), si \(T^\nu z\in I_e(Y)\), exige \(z\ge a\)
y, cuando \(z3^W<2^{16}(Y+1)\), también
\(2^{16}3^{w_\nu(z)}\le2^\nu3^{W+e}\).
Es la definición [`cierre`](../../depuracion/fase4_20261218/lean/BandaPar.lean).

Elegir \(K\ge4C(a+32)\), \(s\ge2C\) y un v positivo. Poner
\[
 x=a+2^{16}3^K v,\qquad X=T^{16}x=Y+3^{W+K}v.
\]
Se exigirá \(2^s\mid X+1\). Así \(X>x\) y desde X se dan s pasos
impares. En los primeros 16 pasos no se rebasa \(B=Cx\), por
\(T^j x\le2^j x\). Al final de la racha ya se rebasa B.

Si un menor saliera por el mismo sitio, tendría que alcanzar el último
punto interior, \(T^jX\) para algún \(0\le j<s\). Al quitar los últimos
j pasos a ese visitante, con e pares entre ellos, queda un sitio de
\(I_e(X)\). Aquí se cruzan dos exigencias sobre **el mismo prefijo**
del visitante.

* Por [`forzado` de F4](../../depuracion/fase4_20261218/lean/RestarPar.lean),
  debe haber usado más de \(W+K+e\) pasos impares.
* Escribir el sitio como \(A+d\) con \(d=3^e3^{W+K}v\). Por la
  banda, \(0<A<3^e(Y+1)\). Se tiene \(2B(Y+1)\le K3^{W+K}v\)
  y por tanto \(2BA<Kd\). El [lema del potencial](CodexBLejos.md#por-qué-otro-socio-tampoco-ahorra-la-altura)
  permite menos de K impares si se mantiene la ruta bajo el techo.

Para la desigualdad intermedia basta
\(2^{16}(Y+1)\le3^W(a+32)\) y
\(x\le2\cdot2^{16}3^K v\), que se siguen de \(W\ge11\) y de la
elección de K. Se demuestra así la incompatibilidad, con ambos relojes
libres. [`tope_peso`, `prohibido`, `coeficiente` y `altura`](lean/CodexBReservaCaja.lean).

## Elegir un socio en la primera fecha permitida

El número \(T^h a\) es unidad módulo tres. Invertir un paso impar,
intercalando divisiones por dos si hace falta, permite llegar a otra
unidad en a lo sumo cuatro pasos de T. En efecto, para una unidad U
entre \(2^jU-1,\ 1\le j\le4\), hay un múltiplo de tres que no
es múltiplo de nueve. Se toma como preimagen su cociente por tres.
Repitiendo \(K+h\) veces, se obtiene un z y un reloj
\(\ell\le4(K+h)\) con
\[
              T^\ell z=T^h a,\qquad w_\ell(z)=K+h .
\]
Por levantamiento, \(Z=z+2^{\ell+16-h}v\) satisface \(T^\ell Z=T^h x\).

Poner \(D=4(K+1)+2\), \(J=2D\). Las dos condiciones en v son
\[
   2^s\mid Y+1+3^{W+K}v,\qquad
   3^J\mid z+1+2^{\ell+16-h}v .
\]
Hay una progresión positiva de paso \(2^s3^J\) por el teorema chino
de los restos. Tomar
\(y=2^J(Z+1)/3^J-1\). La racha impar de y llega a Z en J pasos.
Como \(Z+1\le2^D x\) y \(2^J2^D\le3^J\), se obtiene \(0<y<x\).
El reloj fijo es \(i=J+\ell\le12(K+1)+4\).

En el caso \(h=1\), ningún menor alcanza a x mismo porque \(3\mid x\).
En el caso \(h=0\) la visita construida llega directamente a x.
En ambos casos la clave del primer encuentro da \(m\le4x\). Por
actividad a techo \(Cx\), \(2n>Cx\ge8Mx\), luego \(n>Mm\).

[Construcción inversa](lean/CodexBSubidaPar.lean) ·
[Levantamiento simultáneo y fecha](lean/CodexBRamasCaja.lean).

## Dónde queda en el árbol

El paso de x es \(2^{16+s}3^{K+J}\). En la raíz → padre r →
subfamilia se han fijado **s bits y \(K+J-2\) tritos adicionales**.
La elección \(s=2C,\ K=4C(a+32)\) funciona en cada fila. Las longitudes
son suficientes y no se optimizaron. Como \(a\le2892871\), se puede
usar una misma K en todos los padres. El reloj i puede variar por padre.
El [resultado de progresiones mixtas](CodexBVueltas.md#la-misma-clase-en-cada-progresión)
permite elegir la identidad después de fijar esas cifras.

