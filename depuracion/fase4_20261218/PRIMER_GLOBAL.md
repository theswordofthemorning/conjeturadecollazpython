# Leonas y Perdices · El primer entero y la primera progresión

[Estado](ESTADO.md) · [Cimas de precio](CIMAS_PRECIO.md) ·
[Fechas en los padres](FECHA_DOBLE.md) · [Reproducción](control/comprobarPrimerGlobal.sh)

**En el paso 389 el primer entero que aún espera es 1.200.991.791.**
Su fecha exacta es 397. El visitante 945.984.843 usa dos pasos.
El reloj del visitante es libre tanto en esta afirmación como en
la exclusión de cualquier visita anterior.

En el mismo origen, toda progresión de paso \(2^{389}\) por
cualquier factor impar mantiene esperas finitas arbitrariamente
largas, con el orden máximo de densidad. Así se cubren también
todas las precisiones ternarias por encima de 14 para el mínimo
global. Que una progresión tenga esas esperas deja abierta la
posibilidad de que cada uno de sus miembros encuentre un socio.

## F4-316. Qué se minimiza

Usamos \(T(x)=x/2\) en los pares y \((3x+1)/2\) en los impares,
continuando en 1. \(w_i\) cuenta las entradas impares de fechas
0 a \(i-1\). El precio de un camino es \(G_i(x)=3^{w_i(x)}/2^i\).
Sean
\[
 H(x)=\min\{j\ge0:\exists\,0<y<x,\ d\ge0,\ T^d y=T^j x\},
 \qquad \min\varnothing=\infty .
\]
Para un entero \(J\) de la tabla y **cualquier** entero positivo
impar \(m\), tomamos los mínimos sobre \(x\ge2\).

* \(a_J\) pide \(H(x)>J\) en el propio natural.
* \(b_J(m)\) pide que en \(P=x+2^Jm\mathbb N\) los valores
  finitos de \(H\) no tengan tope.
* \(c_J(m)\) pide en la misma \(P\) densidad relativa de \(H>n\)
  de orden \(2^{-(1-\beta)n}/(n+1)^{3/2}\), con
  \(\beta=H_2(\log_3 2)\) y constantes que pueden depender de \(P\).

| Desde \(J\) | Hasta \(J\) | \(a_J\) | \(b_J(m)=c_J(m)\) |
|---:|---:|---:|---:|
| 378 | 396 | 1200991791 | 1200991791 |
| 397 | 430 | 1827397567 | 1827397567 |
| 431 | 432 | 1827397567 | 2788008987 |
| 433 | 440 | 2788008987 | 2788008987 |

[Datos exactos](evidencia/primerGlobal/minimos.csv).
La columna final vale además para exigir la propiedad a todos
los \(m\) simultáneamente, o para usar \(\sup_P H=\infty\)
contando posibles valores infinitos. **En 431 y 432** la
distinción entre el entero y su familia afecta ya al mínimo.
No se ha aumentado el corte de la cobertura.

En 389 se tiene \(J=16+373,\ x=110127+589824\cdot2036\).
Así el mínimo entre todos los naturales coincide con el menor
inicio de los [mínimos por padre](FECHA_DOBLE.md) en esas
precisiones. Se ha verificado además en el propio entero la
condición \(S_\infty\) de [F4-314](CIMAS_PRECIO.md).

## F4-317. Agotar el reloj del visitante

Decimos que \(y\) conserva altura hasta \(D\) si
\(G_i(y)\ge1\) para \(0\le i\le D\).
Fijamos \(D=448,\ B=2788009000\). El único dato de recuento
masivo que se necesita es que **ningún** \(0<y\le B\)
conserva altura hasta \(D\). En lo que sigue los relojes del
visitante no se acotan por definición.

**Bandas.** Sea \(Z=T^j x,\ W=w_j(x)\) y
\(A=2^j(Z+1)/3^W\le B+1\). Un pase es una llegada \(T^d y=V\)
con
\[
 V=3^h(Z+1)-e,\quad 1\le e\le 2^h,\qquad
 \lambda=2^{d-j}3^{W+h-w_d(y)}\le1 .
\]
En igualdad pedimos \(y<x\). Si existe uno para ese destino,
escoger el de menor reloj. Su origen cumple \(0<y<A\), por el
piso \(G_d(y)y\le V\). Todo prefijo suyo conserva altura, pues
quitar uno de precio inferior a uno daría un pase estrictamente
mejor y más corto. Así \(d<D\). Por tanto basta buscar con
\(w_d(y)\le W+h+u,\ u=D-W\) en estos ejemplos.
La reducción no depende del número de cifras del parámetro.

**Visita física.** Para cada \(i\le D,\ 3^p<2^i\), tenemos
\[
         3^p(X+i)<2^i X,\qquad X=128724.
\]
El [cálculo de los márgenes](lean/PrimerGlobal.lean) está
verificado en el núcleo. Basta el máximo exponente admisible,
comprobando el índice de la potencia siguiente. El margen se
conserva al aumentar \(X\). Si se pierde altura por primera vez
en \(i\), se tiene \(T^i y\le G_i(y)(y+i)\) por
[PrecioNatural](lean/PrecioNatural.lean). Así, para \(x\ge X\),
todo \(y\le x\) que pierda altura en los primeros \(D\) pasos
ya ha estado por debajo de \(x\) en un paso positivo.

Si \(y<x\le B\) alcanza \(Z\), elegir un visitante de menor
reloj entre los menores. Todos sus sitios tras el inicio y
hasta el encuentro son al menos \(x\), pues de otro modo se
acortaría. Si durara \(D\) pasos conservaría altura hasta \(D\),
contradicción. En consecuencia, basta buscar con peso a lo sumo
447. [UltimaAltura](lean/UltimaAltura.lean) comprueba ambas
reducciones bajo las hipótesis de agotamiento y margen.
En la del precio no se presupone \(y<x\) en las mejoras estrictas.

## F4-318. Dos controles de la parte finita

**Por altura.** Para \(0<y\le B\) sólo
[ocho orígenes](evidencia/primerGlobal/alturas.csv)
conservan altura hasta 378. La mayor primera pérdida se da en
447. [El primer programa](control/alturaPorPeso.cpp) elige
7495 prefijos de 18 bits por pesos y trata tramos de doce bits
con el margen exacto en cada fecha. [El segundo](control/alturaPorSitio.cpp)
obtiene el mapa de cada tramo de catorce pasos por dos
evaluaciones en sitios separados por \(2^{14}\). Descarta un
resto si su representante ya cayó y la pendiente en esa caída
es menor que uno. Por eso quedan 735 restos no nulos.
Después sólo compara con el supuesto piso \(y\) al final de cada
tramo. Los 20 que llegan al extremo se revisan paso a paso, con
la recta entera del núcleo y sin usar la tabla del primer método.
Se comprueban también bordes a ambos lados del primer origen.
Los enteros \(2\le y<X\) bajan en 135 pasos como máximo por
[control directo](control/primerGlobal.py).

**Por destino.** Para las [once consultas](evidencia/primerGlobal/bandas.csv)
se comparó la ventana de [F4-250](INTERVALO_VISITA.md) para el
sitio físico y el transporte de [F4-270](SALIDA_BANDAS.md) para
las bandas con una tercera cuenta en el representante natural.
Se incluye un descenso de reloj cero del visitante.

Cuando \(3^W>2^j\), en un pase de menor reloj \(d>0\) el primer
paso es impar y \(\lambda\ge2/3\). En otro caso al quitar ese
paso habría mejorado el precio. Con \(p=w_d(y)-h\) y \(d\)
fijo, esto deja **a lo sumo un** \(p\), el mínimo que da
\(2^d3^W\le2^j3^p\). Puesto que el prefijo conserva altura,
\(G_d(y)y\le V\le G_d(y)(y+d)\). Para hallar todas las bandas
basta inspeccionar los impares de
\[
             2^d Z/3^p-d\le y<2^d(Z+1)/3^p.
\]
Tras avanzar se recupera \(h=w_d(y)-p\), se comprueba \(e\)
y se considera el desempate. La ventana no recorre los
\(2^h\) extremos de una banda.

Para el sitio físico se cotejó también que, con ese \(p\),
\(2^j3^{p-1}(x+d)<2^d3^W x\) en las fechas \(1\le d<D\).
Un visitante físico de reloj mínimo conserva altura hasta \(d\)
por el argumento del margen. Luego no llega con peso menor que
\(p\). Si tiene peso mayor, o con el mismo peso da
\(\lambda<2/3\), al retirar el primer paso queda una mejora de
precio directa. Para estos datos la existencia de un pase
directo se coteja con una llegada desde un positivo menor. La
cuenta de F4-250 comprueba aparte la visita física.

## F4-319. Los cambios de mínimo

Las primeras fechas de los tres inicios de la tabla son
**397, 433 y 442**. En cada caso se excluye una visita un paso
antes, con la llegada del visitante a reloj libre. Esto excluye
todas las anteriores por prolongación. Las
[citas positivas](evidencia/primerGlobal/citas.csv) valen para
progresiones binarias completas. Si \(T^j x=T^d y\) con
\(p=w_d(y)\le W,\ 0<y<x,\ 2^d3^{W-p}\le2^j\), entonces
\(y+2^d3^{W-p}q\) acompaña a \(x+2^j q\) para todo \(q\ge0\).
El origen 217740015 ya tiene ese certificado en 378.
El primero de la tabla lo tiene en 397.

En el segundo inicio, \(x=1827397567\), el margen de la familia
se adelanta dos bits. Para \(x+2^{431}q\), si \(q\) es impar
hay descenso en 432. Si \(q=2r\) la entrada de 432 es
\(U=2957858912+3^{273}r\). Para \(r\) par hay descenso en 433.
Para \(r\) impar,
\[
  T^{23}(1729213167+2^{23}3^{258}r)=3U+1,
\]
y el paso siguiente coincide con \(T U\). En las cuatro clases
módulo 4 se certifica un socio menor para 433 en
[PrimerGlobal](lean/PrimerGlobal.lean). Por tanto la espera
física del inicio dura hasta 433, pero desde el bit 431 ningún
miembro de su clase espera más de 433.

Para excluir todos los demás inicios inferiores en cada tramo
usar la pérdida de altura junto al margen, los pequeños y las
ocho excepciones. Toda caída se eleva a la progresión binaria
del mismo plazo. Para probar el orden máximo en cada ganador
de la última columna usar \(S_\infty\) en las fechas 396, 430
y 440 respectivamente, y [F4-314](CIMAS_PRECIO.md) para todos
los bits anteriores. La prueba escribe los cuantificadores en
este orden para que el módulo impar sea arbitrario.

### Reproducción

```bash
bash control/comprobarPrimerGlobal.sh datos
bash control/comprobarPrimerGlobal.sh formal
```

[Versión, axiomas y reproducción](evidencia/primerGlobal/axiomas.txt).
Los barridos, la ausencia de visitantes en las ventanas y la tabla
de mínimos son cálculos externos exactos con los controles
descritos. La prueba de orden máximo combina esos cálculos con
el argumento escrito de F4-314. La formalización es parcial.
