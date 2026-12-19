# De una discrepancia a todo un bloque

[Ley del mínimo](LEY.md) · [Ternas](TERNAS.md) · [Última capa](CAPAS_ALTAS.md)

Dos positivos son de la misma clase si sus trayectorias clásicas se
reúnen, con dos índices naturales libres. Para \(a>1\), \(w>0\), la
marca \(F(x)\) del padre \(a+wt\) dice que el mínimo positivo de la
clase de \(x\) es uno de sus miembros. Retirar el padre significa que
cada miembro se reúne con algún positivo menor. Equivale a que esa
marca nunca sea verdadera. El observador \(x\) puede estar en otro
residuo.

## El filtro que se puede comprobar mirando los dos caminos

Fijar enteros \(m\ge1,D,B\ge0\), \(x>0\), y definir

\[
 k=\lfloor\lfloor\log_2 x\rfloor/m\rfloor,\quad
 y=3(x+D)+2=T(2(x+D)+1).
\]

`Reunion m D B x` exige lo siguiente en el [lector de T](PAREJAS.md).

1. En la fecha k se reúnen \(x,x+1,\ldots,x+2D\) con el mismo
   número de impares. La igualdad vale para toda la progresión
   \(x'\equiv x\bmod2^k\).
2. Los estados de \(x\) y \(y\) tienen desnivel superior a B,
   incluyendo el 1 inicial del exponente de \(y\), y la altura mayor
   supera \(3^B\) veces la menor en el mismo sentido.
3. Cada una de las \(2D+2\) entradas es rápida. Para una entrada
   \(z\), con \(l=\lfloor\log_2 z\rfloor\), significa que alguna
   fecha \(j\le512l\) satisface \(T^j z<l^{42}\).

El punto 3 tiene excepciones de peso finito. Se conserva la fecha
del corte elegido por la prueba de Banthia y se cobra en los orígenes
por [Fibras](lean/Fibras.lean) y [CorteMovil](lean/CorteMovil.lean).
Sobre \(2^{2^n}\le z<2^{2^{n+1}}\), con \(n\ge8\), se usa un
horizonte \(256\cdot2^{n+1}\) y barrera \(2^{42n}\).
La razón de la serie es \(4(387/400)^{42}<1\).
Véanse [Rapidos](lean/Rapidos.lean) y [FilaRapida](lean/FilaRapida.lean).
El [perfil del ritmo](RITMO.md) permite añadir más condiciones.

## El filtro que sigue abierto

El retiro de un padre equivale, para cualquier elección fija de los
tres parámetros, a

\[
 \sum_{\substack{x>0,\ \mathrm{Reunion}(m,D,B,x)\\
                  F(x),\ \neg F(y)}}\frac1x<\infty .
\]

También equivale a la finitud al invertir las dos marcas. Para la
versión universal se conserva `Reunion` y se sustituye la condición
sobre las marcas por que \(x,y\) **jamás** se reúnan. La finitud
entonces equivale a que todo positivo llegue a 1.
Es la diferencia entre `Reunion`, que comprueba la reunión del bloque
izquierdo y la separación al corte, y `Falla`, que incluye la condición
permanente.

## Por qué el bloque completo queda forzado

Considerar más generalmente una propiedad F que se conserve de \(z\)
a \(Tz\) para \(z\ge M\) y tenga densidad común entre cero y uno
en las progresiones. Para la marca de un padre con algún mínimo
estas hipótesis se siguen de la [ley](LEY.md), con \(M=0\).

1. Por el control de la variación de Banthia, exigir F en todo el
   intervalo de radio \(2D\) alrededor de un punto conserva su
   densidad. Llamar G a esta condición.
2. El argumento de [Victus 2](../victus2_20261218/lean/Divergencia.lean)
   fuerza variación armónica infinita entre \(G(\lfloor i/2\rfloor)\)
   y \(G(i)\). Hasta \(2N\), con peso \(1/(i+1)\), la suma con signo
   de las ganancias menos las pérdidas es a lo sumo 1. Por ello
   diverge la suma de las pérdidas.
3. En una pérdida suficientemente alta hay un elemento que falla
   cerca de \(i\). Si fuera par, su mitad pertenecería al intervalo
   anterior y conservaría F. El elemento es \(2(x+D)+1\) y su imagen
   es y. Se obtiene F en todo \([x,x+2D]\), con \(i=2x+e\),
   \(0\le e\le4D+1\). La multiplicidad acotada preserva la divergencia.
4. Salvo peso finito la lista de esas formas afines queda en dos
   estados y los distintos están lejos. Los colores se conservan hasta
   k si \(M=0\), o con \(m\ge2\) para x suficientemente grande, pues
   \(M2^k\le x\). Al haber dos colores, todas las formas del primer
   color comparten un estado. La unión de las excepciones de rapidez
   todavía tiene peso finito. Repetir con el complemento da el otro
   sentido.

[Perdida](lean/Perdida.lean), [Meseta](lean/Meseta.lean),
[HijoImpar](lean/HijoImpar.lean), [ColoresAltos](lean/ColoresAltos.lean),
[AlturasAfines](lean/AlturasAfines.lean), [TodasJuntas](lean/TodasJuntas.lean)
y [CriterioBloque](lean/CriterioBloque.lean).

## Una prueba de resistencia del criterio

La propiedad `Pasa a` significa visitar \(a\) con T, incluida la fecha
cero. Para \(a>8,\ 3\nmid a\) tiene densidad estrictamente intermedia
y se conserva por encima de a. Con \(m\ge2\) se obtienen también dos
series divergentes de discrepancias de visita. En esos pares toda uve
de T, si la hay, exige que alguna rama haya pasado previamente por a.
La marca de visita puede perderse al salir de a, mientras la marca
del mínimo es constante en la clase entera. Este ensayo distingue
qué parte de un posible argumento necesita esa constancia global.
[Victus 2](../victus2_20261218/lean/PasoNecesario.lean) ·
[Extensión al salón largo](SALON_LARGO.md).
