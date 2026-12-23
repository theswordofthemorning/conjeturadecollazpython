# El precio que se ve desde todas las copias

[Inicio](README.md) · [Fase 3, permanencia](../../depuracion/zorro20261213/victus3_20261218/PERMANENCIA.md) · [F4-358 a 361](../../depuracion/fase4_20261218/PRIMER_PRECIO.md) · [Altura del encuentro](CodexBLejos.md)

## Dos órdenes, tres relojes

En el atajo T, \(w_j(x)\) cuenta impares antes del paso j y
\(\lambda_j(x)=3^{w_j(x)}/2^j\) es el factor que multiplica un
incremento inicial divisible por \(2^j\). Sea \(x>0\).

* \(H(x)\) es la primera fecha j en que \(T^j x\) recibe la visita
  de un positivo menor que x. El visitante elige libremente su reloj.
* \(H_{\rm pr}(x)\) es la primera j en que algún \(z>0\) llega
  en i pasos al mismo sitio con \(\lambda_i(z)>\lambda_j(x)\),
  o en igualdad con \(z<x\). Puede incluso ser \(z=x\) a otra fecha.
* \(H_b(x)\) pide en la primera definición que **ambas rutas**, hasta
  la cita inclusive, quepan bajo el techo b. Si no hay cita el valor
  es infinito en las tres definiciones.

Las copias en torno a x son \(X=x+2^J3^K t\) con \(t\ge1\).
«En todas las copias suficientemente precisas» significa que existe
un umbral común para J y K válido para **cada** t positivo.
Es [`cerca` y `todas`](lean/CodexBEntorno.lean).
Para un miembro de uno de los 6800 padres, los múltiplos con
\(J\ge16,\ K\ge2\) fijan \(J-16\) bits y \(K-2\) tritos más
abajo del padre. En esa subfamilia se excluye el propio centro al
formular los límites.

**Demostrado en Lean.** Si \(H_{\rm pr}(x)=h<\infty\), existe
\(A=A(x)\ge1\) tal que, para cada entero \(C\ge A\),
\[
               H_{CX}(X)=h
\]
en todas las copias suficientemente precisas. El umbral puede depender
de C. Hasta la fecha \(h-1\) se excluye incluso al visitante cuya ruta
quepa sin exigir nada de la del origen.
Si \(H_{\rm pr}(x)=\infty\), para cualesquiera C y j fijos no existe
esa visita en los primeros j pasos, incluido el paso cero, en todas las
copias suficientemente precisas.
[`exacta`, `criterio` y `sin_visita`](lean/CodexBPrimeraAcotada.lean).

La ley local de F4-361 se refiere a densidades de \(H(X)\) sin techo.
Aquí el control de altura permite sustituir una declaración de densidad
por una universal para el reloj bajo techo. Un visitante que llegue
antes en una sucesión de copias cada vez más precisas tiene que pagar
una altura relativa que tiende a infinito. La igualdad \(H=H_{\rm pr}\)
en todo entero mayor que uno sigue abierta.

## Por qué el visitante no se puede esconder bajo un techo fijo

Ponga \(a>0\), \(D>0\) y suponga que el visitante y llega a \(a+D\)
en i pasos, todos a lo sumo b, con \(b\le CD\). Si \(3^m\mid D\)
para \(m=2Ca+1\), el [potencial de inversión](lean/CodexBPotencialCaja.lean)
da \(w_i(y)<m\). Al retroceder por una entrada impar, el cociente
\(2ba/D\) baja al menos una unidad y se gasta un solo trito del
incremento. Al retroceder por una entrada par no se gasta ninguno.
Alcanza para deshacer la visita entera mediante
[`RelojPar.resta`](../../depuracion/fase4_20261218/lean/RestarPar.lean)
de la reserva de fase 4. Queda
\[
 y=z+2^i c,\quad z>0,\quad T^i z=a,\quad
 3^{w_i(z)}c=D,\quad w_i(z)=w_i(y).
\]
Además \(2^i\le C3^{w_i(z)}\), por lo que \(i<C+2m\).
Los tres parámetros a, C y m son fijos. El visitante podía elegirse
después de ver D, con cualquier reloj al principio del argumento.
[`corta`](lean/CodexBLlegadaAcotada.lean).

Para una visita a \(T^j X\), escriba \(X=x+2^j q\),
\(a=T^j x,\ D=3^{w_j(x)}q\). Basta usar el factor \(C(x+2^j)\)
en el resultado anterior para cubrir el techo \(CX\).
Si \(y<X\), al comparar
\(z+2^ic\) con \(x+2^jq\), el término que multiplica q decide salvo
empate. En efecto, en el sentido equivocado la diferencia de los
productos cruzados enteros sería al menos uno y
\(q>3^m x\) impide compensarla. En igualdad queda \(z<x\).
Así el visitante se convierte en una mejora por precio en el centro.
[`necesaria`](lean/CodexBPrecioTecho.lean).

A la inversa, para una mejora fija de z basta elegir \(q=3^{w_i(z)}t\)
y levantar z a \(z+2^i3^{w_j(x)}t\). Para \(t>z\) es menor que X.
Ambas rutas caben bajo \(2^{i+j}X\), usando \(T(n)\le2n\).
Las mejoras se prolongan por un sufijo común. Al reunir un número
finito de exclusiones anteriores se obtiene la primera fecha exacta.

## Un solo centro por clase que escapa

Un origen es **permanente por precio** si \(H_{\rm pr}(x)=\infty\).
Por otra parte, X está **activo a altura b** si sale de b y es el menor
positivo que tiene esa primera salida. Es un criterio de orden físico
y decidible para cada b finito. Escriba \(B_X\) para la primera altura
a partir de X donde deja de estar activo, con infinito si no la hay.

**Demostrado en Lean.** Para \(x\in\mathcal O\),
\[
 H_{\rm pr}(x)=\infty \quad\Longleftrightarrow\quad
  \forall C\ge1\ \exists k\ \forall J,K\ge k\ \forall t\ge1,\quad B_X>CX.
\]
Incluso basta, para cada C, encontrar una copia así a precisiones
arbitrariamente altas. En cualquier otro centro positivo hay un A
finito tal que, para cada \(C\ge A\), todas las copias suficientemente
precisas están inactivas a altura \(CX\).
[`equivalencia` y `frecuente`](lean/CodexBPermanentePrecio.lean).

Para ver la dirección difícil, una órbita que repite acaba batiendo
su propio precio al omitir vueltas, porque la pendiente de un ciclo
positivo es estrictamente menor que uno. Por tanto la órbita de un
permanente es inyectiva. Para ésta hay un D finito con
\(T^j x\le D\lambda_j(x)\) en **todas** las fechas. Se corta cuando
ya se dejaron atrás los sitios pequeños y se usa la cota de cola
`PrecioCamino.alta` de fase 4. La inyectividad implica
\(T^j x\longrightarrow\infty\), luego también
\(\lambda_j(x)\longrightarrow\infty\).
[`uniforme` y `sube`](lean/CodexBPrecioOrbita.lean).
Se elige una fecha fija con pendiente mayor que C. En la copia,
el origen ya tiene que haber salido para entonces. Si alguien menor
compartiera su primera salida, la cita ya habría ocurrido dentro del
techo, pues un punto exterior tiene a lo sumo una preimagen interior.
La exclusión de visitas anteriores lo impide.

Por último, en una clase de T sin repetición el orden por precio con
desempate por entero es total y estricto. Los predecesores de x están
acotados por el mismo D anterior. Hay un primero y es único. Esta
parte recupera la permanencia de fase 3 con las dependencias usadas
aquí. La caracterización por copias da **exactamente un centro** con
la divergencia anterior por cada clase que escapa, y ninguno en las
clases que repiten.
[Orden](lean/CodexBOrdenPrecio.lean) y [representante](lean/CodexBCentroFuga.lean).

El mínimo físico de una clase y su primero por precio podrían ser
distintos. La prueba no usa su coincidencia. Si se excluyera toda
fuga todavía habría que excluir ciclos de T distintos de la vuelta
de 1 para resolver Collatz.
