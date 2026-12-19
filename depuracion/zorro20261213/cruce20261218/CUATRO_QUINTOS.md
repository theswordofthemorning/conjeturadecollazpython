# Ratón y Leonas · Primeras entradas y visitas a potencia cuatro quintos

[Cuenta de banda](CUENTA.md) · [Progresiones](DIRECTA.md) · [Lector](RETIRO_FINITO.md) · [Controles](CONTROL.md)

En los positivos, \(C(x)\) es \(x/2\) para un par y \(3x+1\) para
un impar. \(S\) aplica el paso impar y retira todos los factores de 2.
Se continúa después de 1. Una unidad es un entero primo con 3.
Escribimos \(\alpha=10,42818\) y \(\beta=3,47606\). Los logaritmos de
los plazos son naturales.

## Dos garantías finitas en Lean

Para \(k\ge1\) entero tenemos las siguientes poblaciones.

1. **Antes de una raíz fija.** Para toda unidad impar \(a>1\) hay
   al menos \(\lceil 2^{4k}/224\rceil\) unidades impares \(x\) en
   \([a,2^{5k}a)\) con \(S^r x=a\) y \(C^{r+s}x=a\). Todos los sitios
   impares anteriores superan \(a\). Los relojes \(r,r+s\) están
   acotados por \(\beta,\alpha\) respectivamente multiplicados por
   \(\ln((x-1)/(a-1))\) y también por esos factores multiplicados
   por \(\ln x\). La raíz cuenta con tiempo cero.
   [Cuenta](lean/CuentaRapida.lean) y [relojes](lean/TiempoRapido.lean).
2. **En una banda prescrita.** Sean \(b\le H\) una unidad impar
   positiva y \(N\ge2^{5k+13}H\). Hay al menos
   \(\lceil 2^{4k}/224\rceil\) impares distintos \(z\) en
   \(N/3<z<N\) cuya primera visita por \(S\) a \([1,H]\) es en \(b\)
   y tarda a lo sumo \(\beta\ln(z/H)\). Llegan a \(b\) por \(C\)
   en a lo sumo \(\alpha\ln(z/b)\). El caso \(b=H=1\) da la misma
   garantía para la banda de Banthia.
   [BandaCuatroQuintos](lean/BandaCuatroQuintos.lean).

Al multiplicar la escala por 32 el numerador garantizado se multiplica
por 16, de donde sale el exponente \(4/5\). La cota lineal de
[Tronco](TRONCO.md) termina por ganar en escalas mucho mayores.
Estos resultados usan definiciones y lemas de inversión de Banthia
y una tabla propia. Son independientes del certificado grande de
`Level.Count`.

## Un árbol de impares sin duplicados

Desde \(x=a\), tomar los hijos \(y=(2^e x-1)/3\) con \(1\le e\le12\),
\(2^e x\bmod9\in\{4,7\}\) y \(c+e\ge2\). Se empieza en \(c=0\)
y se da al hijo \(c'=\min(7,c+e-2)\). Eliminar las potencias de dos
devuelve al padre en un paso de S. Si hay \(r\) pasos hacia atrás
y los exponentes suman \(s\), vale \(s\ge 2r+c\) y se conserva

\[
 2^s(a-1)+3^r2^{s-2r}\ \le\ 3^r x\ \le\ 2^s a.
\]

Se prueba por inducción usando \(3y+1=2^e x\). Para \(r>0\) esto
fuerza \(x>a\). En particular el camino hacia la raíz es el de la
primera entrada y toda rama se recupera leyendo el mismo entero hacia
delante hasta la raíz, sin repetirlo en otra rama.
[Reserva](lean/ReservasRapidas.lean) · [Primera entrada](lean/PrimeraRama.lean)
· [Unión disjunta](lean/ParticionRamas.lean).

Se cuentan los nodos interiores \(2^s<2^{5k}3^r\). Tienen
\(x<2^{5k}a\) y \(r<15k\), pues \((4/3)^r<2^{5k}\) y \((4/3)^3>2\).
Esto prueba que la expansión es finita. La reserva da
\(2^s(a-1)\le3^r(x-1)\). Para los relojes se usa que si
\(2^{s+t}v\le3^r u\), \(2r\le s\) y \(u,v>0\), entonces

\[
 r+2t\le\beta\ln(u/v),\qquad r+s+7t\le\alpha\ln(u/v).
\]

Basta sustituir \(\ln(u/v)\ge(s+t)\ln2-r\ln3\). Las desigualdades
entre coeficientes se verifican en `Rapidez.pagos` en [TiempoRapido](lean/TiempoRapido.lean).

## De una tabla pequeña a la cuenta

Sea \(U=10^7,\ A=24082246,\ B=17411012\), con
\((A/U)^5\le3^4,\ (B/U)^5\ge2^4\). Se asigna un peso entero \(w(x,c)\)
entre 18124 y \(10^6\) a cada unidad módulo \(3^7\) y saldo
\(0\le c\le7\). Para los hijos legales se exige

\[
 U w(x,c)\ \le\
 \sum_e \left\lfloor A U^e/B^e\right\rfloor w(y,c').
\]

El octavo dígito ternario del padre debe ser el mismo para todos
sus hijos. Se comprueban los tres valores posibles. Así salen las
34 992 verificaciones del [generador](control/pesos_rapidos.py) y
del [núcleo Lean](lean/TablaPresion.lean). [ExtiendePresion](lean/ExtiendePresion.lean)
pasa de la tabla a todas las unidades positivas. En la verificación
también se comprueba el tope de cuatro hijos.

La cantidad

\[
 2^{4k}\,\frac{(A/U)^r}{(B/U)^s}\,\frac{w(x,c)}{10^6}
\]

es al menos \(2^{4k}/56\) en la raíz. La suma en los hijos alcanza
la cantidad del padre. Al salir de los interiores cada hoja paga
a lo sumo 1 por las desigualdades de las potencias quintas.
Con \(I\ge1\) interiores hay a lo sumo \(1+3I\) hojas. Luego
\(2^{4k}\le56(1+3I)\le224I\).
[Precio](lean/PrecioRapido.lean) · [Parada](lean/TechoRapido.lean).

## Llevar la cuenta a la banda

El lema `Gate.lift_shift` de Banthia con reserva cero da una unidad
impar \(H<a\le32H\) con \(3a+1=2^t b\). Todo interior cumple
\(256x\le N\). Escoger \(e\ge11\) con \(2^e x<9N\le2^{e+1}x\)
y escribir \(e=i+j,\ 3\le i\le8,\ j\ge3\), con
\(2^e x\equiv 2^j+3\bmod 9\). El período de 2 entre las unidades
módulo 9 da el ajuste. Los enteros

\[
 y=(2^i x-1)/3,\qquad z=(2^j y-1)/3
\]

satisfacen \(9z=2^e x-2^j-3,\ N/3<z<N,\ z>y>x\),
\(z\ge2^{e-4}x\). El mapa a \(z\) es inyectivo porque \(S^2z=x\).
Antes de \(b\) ningún impar baja a \(H\). Para pagar el reloj de S
se aplica la desigualdad anterior con \(v=H\) y \(e-4\) bits extra.
Para el de C se usa \(v=b\) y \(e+t-7\) bits extra, pues
\(2^t b\le8(a-1)\).
[Dos pasos](lean/DosEnBanda.lean) · [Posición](lean/AlturaEnBanda.lean)
· [Pago de los extremos](lean/CobroDeExtremos.lean).

## La prueba de retiro más corta de estas tandas

Sea \(R(X)=\lfloor(3X+1)/2\rfloor\), \(X<2^{19+d}\), y sea
\(D_d\) el [lector de dos pasos](RETIRO_FINITO.md). Para un mínimo
de componente \(1<u\le X\) se dispone de una unidad impar \(a\)
a lo sumo a dos pasos clásicos de \(u\), con \(u\le a\le R(X)\).
La primera garantía hace que el lector devuelva exactamente \(u\) en
al menos \(\lceil 2^{4k}/224\rceil\) posiciones de cualquiera de las
siguientes muestras.

* En \(0\le i<N\), leer \(i\), con \(N\ge2^{5k}R(X)\).
* Leer \(Mi+r\) en el mismo intervalo si se tiene
  [`Cabe M r t K`](DIRECTA.md) y \(2N\ge2^{K+5k}R(X)\).
  Cada \(x\) de los interiores es unidad. Puede emplearse como
  destino inmediato del prefijo, lo que ahorra un factor dos.

Por tanto, para retirar un padre hasta \(X\) basta que **224 veces**
el número de respuestas en su resto módulo 589824 sea estrictamente
menor que \(2^{4k}\). Para probar llegada a uno de todo el intervalo
se cuentan las respuestas distintas de 1, incluido el cero.
[LecturaDeRamas](lean/LecturaDeRamas.lean) y [RetiroRapido](lean/RetiroRapido.lean).
La tabla da el máximo de respuestas admisibles con esa desigualdad.

| \(k\) | \(N\) mínimo en la muestra natural | Máximo |
| ---: | ---: | ---: |
| 1 | \(32R(X)\) | 0 |
| 2 | \(1024R(X)\) | 1 |
| 3 | \(32768R(X)\) | 18 |

Lo pendiente es **acotar por arriba** esas respuestas para \(X\)
arbitrariamente grande. Las visitas construidas dan la desigualdad en
el otro sentido bajo la existencia del mínimo. Un visitante con
descenso propio también puede compartir clase con ese mínimo.

## Control independiente

[Cuotas](control/cuotas.py) vuelve a recorrer las trayectorias por
el mapa clásico, mide los dos relojes hasta cada umbral, comprueba la
primera entrada por impares y detecta duplicados dentro de cada caso.
Los logaritmos se acotan por debajo mediante los primeros trece
términos de \(2\operatorname{atanh}((x-y)/(x+y))\), tras separar
potencias de 2. En [162 casos](evidencia/cuotas.csv) se verificaron
421 290 recorridos, con \(k=1,2,3\), diez umbrales y tamaños en el
borde inferior, una unidad después y una unidad antes del cuádruple.
El recuento incluye las repeticiones entre casos.
