# Codex B · La primera reunión en el quinto paso

[Origen de las progresiones](../CodexBNueve/CodexBNueve.md) ·
[Cuatro resultados](CodexBSaldo5.csv) · [Enteros concretos](CodexBEnteros5.csv) ·
[Lean](CodexBQuinta.lean) · [Registro](CodexBLean5.txt)

## 1. Un mínimo entre todos los visitantes

Raíz → padre \(x=r+589824t\) → cero bits adicionales y b tritos,
\(t=t_0+3^b v,\ v\ge0\). Mapa \(T(z)=z/2\) en par, \((3z+1)/2\)
en impar, también tras 1. \(H(x)\) es la primera fecha j tal que
algún \(0<y<x\) alcanza \(T^j x\) en cualquier número de pasos.

La tabla da la densidad natural relativa de \(H(x)=J\) dentro de
cada subfamilia, en fracción de uno. Los mismos límites valen para
la fracción en \([X,2X)\), con \(X=2^{16}3^{1600}\). Los límites
están redondeados hacia fuera. Se permiten todos los visitantes
y todos sus relojes, sin suponer Collatz.

Padre | b | t₀ | J | Piso | Techo
---:|---:|---:|---:|---:|---:
524287 | 14 | 32521 | 5 | 0,900470744805 | 0,906555246046
458751 | 14 | 1671467 | 5 | 0,919815531354 | 0,923539693182
327679 | 12 | 149333 | 1 | 0,996278882308 | 0,996999525632
327679 | 12 | 160268 | 1 | 0,995346701817 | 0,996336982676

**Prueba escrita y recuento exacto externo.** Para toda la progresión
se tiene \(H\le J\) por los [dos visitantes de reloj 30](../CodexBNueve/CodexBCincoJusta.lean)
y las [dos filas de nueve visitantes](../CodexBNueve/CodexBTabla9.lean),
respectivamente, **demostrados en Lean**. Aquí se cuantifica cuándo
el mínimo real coincide con esa fecha. Que ambos techos para J=5
sean menores que uno también demuestra que hay una proporción
positiva con una reunión anterior por otra ruta. Estas subfamilias
ya tienen visita. No se añade su medida a la cobertura de F4-218.

## 2. El primer entero de cada subfamilia

Escribir \(A=J-1,\ W=T^A x\). Para el primer x de las cuatro
progresiones se obtiene exactamente \(H(x)=J\). La última columna
es el máximo, sobre todos los \(0<y<x\), de la primera fecha
estrictamente positiva en que y vuelve a estar debajo de x.

x | W | J | y testigo en J | Pasos de y | Máximo
---:|---:|---:|---:|---:|---:
19182190591 | 97109839871 | 5 | 14952300543 | 30 | 547
985871810559 | 4990976040959 | 5 | 768475922431 | 30 | 550
88080515071 | 88080515071 | 1 | 73317642579 | 15 | 535
94530240511 | 94530240511 | 1 | 59014763775 | 13 | 534

Una reunión previa se prolongaría a W. Entre todas las llegadas
desde un menor a W tomar una de reloj mínimo. Cada paso tras el
origen debe quedar al menos en x, pues el último sitio menor que x
sería otro punto de partida válido, con reloj más corto. Basta
comprobar para cada menor el trayecto hasta su primera bajada de x.
Se comprueba que todos bajan y que ninguno visita W antes de bajar.

* [Primer programa](CodexBPrimera5.cpp). Desde el intervalo de los
  menores, cada estado es una progresión finita. Se divide por la
  paridad y se corta en x. Las preimágenes de W hasta 24 verifican la
  primera etapa. A partir de allí, cada bloque de 12 pasos usa la
  fórmula afín del resto binario y el menor cociente que mantiene el
  tramo sobre x. Una tabla de preimágenes de W comprueba el bloque.
* [Segundo programa](CodexBSegunda5.cpp). Se recorren de entrada
  los \(2^{24}\) restos y se interpola entre dos representantes en
  cada paso. En bloques de ocho, la búsqueda binaria localiza el
  primer cociente que mantiene la altura. Si se visitó W, el extremo
  debe estar en \(W,TW,\ldots,T^7W\). Un filtro de 16 bits detecta
  todos esos casos y se revisa cada uno paso a paso.

**Recuento exacto externo.** Coinciden los [recuentos cada 24 pasos](CodexBEnteros5.csv)
y los cuatro máximos, con [testigos](CodexBTardios5.csv).
**Demostrado en Lean** el paso del control finito al reloj ilimitado
(`libre` y `exacta`), las cuatro visitas positivas y la necesidad
de los plazos por los testigos (`duracion`, `necesaria` y `demora`).
En los teoremas particulares queda como hipótesis `limpia`, que
contiene el barrido de los menores. Las densidades de cada
columna se justifican independientemente de estos cuatro
ejemplos.

## 3. Hasta la primera salida por precio

Como \(H\le A+1\), basta contar \(H>A\). Escribir
\[
 B=b+2+A,\qquad W=W_0+3^B u,\quad u=2^{16-A}v.
\]
Los A pasos propios son impares. Al recorrer v, u es uniforme a
cada precisión ternaria. Según [F4-284 y F4-288 de Astra](../../depuracion/fase4_20261218/RELOJ_NATURAL.md),
en esta progresión la densidad relativa de \(H>A\) es el límite de
las proporciones sin pase a W cuando se deja crecer la precisión.
La hipótesis de altura se cumple. El empate \(2^l3^A=2^A3^p\)
implica \(l=p=A\), lo que sólo devuelve x por la palabra toda impar.
La salida que importa es estricta,
\[
                     3^p2^A > 2^l3^A .                            \tag{1}
\]
Con p impares entre l inversiones de T, una inversión par duplica
el sitio. La impar manda z a \((2z-1)/3\) cuando \(z=2\bmod3\).
Toda inversión legal conserva la positividad. Hasta p=B, la
legalidad de todas las palabras está fijada por \(W_0\bmod3^B\).
En los cuatro casos no se da (1) en esa etapa. La comprobación
poda cuando \(l+B-p>62\). Es correcto porque con p impares una
ganancia estricta implicaría \(l+B-p\le A+\lfloor(B-A)\log_2 3\rfloor\).
Se puede añadir B−p impares para acotar la longitud, sin exigir su
legalidad. Un múltiplo de tres sólo permite duplicaciones.

Se cuentan \(N_l\) prefijos cuya última inversión es el B-ésimo
impar, para \(l\le62\). Se llega a un sitio \(z+2^l u\). En una
continuación de longitud h con d impares hay exactamente un resto
legal de u módulo \(3^d\). Cada impar fija un trito, pues el
coeficiente de la variable libre es potencia de dos.
La primera salida por (1) debe ocurrir en una inversión impar, en
la longitud total
\[
          L_d=A+\lfloor(B-A+d)\log_2 3\rfloor .
\]
En efecto, el paso anterior falló y el factor del último paso es
\(3/2<2\). Todas las comparaciones se hacen con enteros.

El [primer recuento](CodexBQuinta.cpp) clasifica los \(3^{16}\)
restos de u según su primer d de salida, con cero si no salen.
Dos recorridos concuerdan en cada byte y en el histograma de
prefijos. Uno elige distancias entre impares y despeja el numerador
inverso. El otro invierte paso a paso y utiliza la máxima ganancia
con d impares disponibles. La comparación de potencias equivale
en el rango usado a comparar \(7863(p-A)\) con \(4961(l-A)\).
Se revisa cada par y cada ecuación de la recurrencia. Se repitió
la cuenta a 14 y se proyectó la de 16 sobre la de 14.

La [extensión a 22](CodexBVeintidos5.cpp) guarda sólo los aciertos.
El mismo resto puede haber pagado antes por otra palabra. Para
cada d se resta toda clase anterior que lo contiene y se cuenta
una vez cada resto que queda. Se cotejan la construcción del resto
trito a trito con la fórmula del numerador, y la búsqueda en
listas ordenadas con la marcación por bloques. [Detalle de los
aciertos](CodexBNuevos5.csv). Sea U la proporción sin salida
hasta d=22. Es el techo antes de redondear.

## 4. Acotar el exceso al contar rutas hasta un mismo sitio

Se puede pagar una clase por palabra para toda la cola.
[El primer control](CodexBCota5.py) empieza en d=17 y da
[estos pisos](CodexBMedidas5.csv). Para elevar el primero de
0,891277 a más de 0,90 se usaron las salidas hasta 22 y dos
descuentos en los d siguientes.

**Al principio.** Llamar \(P_k(l)\) al número de prefijos que
terminan en el impar B+k a longitud l, de los que todavía se
necesita contemplar la continuación. Partir de \(P_0(l)=N_l\).
Una cota inicial en \(l>L_k\) es la suma de \(P_{k-1}(j)\) con
\(j<l\). Cada término permite un hueco de pares y un impar. En
\(l\le L_k\) se pone cero. Para \(1\le k\le14,\ L_k<l\le L_k+6\),
el [recuento exacto](CodexBInicio5.cpp) permite usar en su lugar
sólo las palabras cuyo u módulo \(3^k\) no ha sido descartado por
ninguna ruta con hasta k impares extra. Se verifica dos veces
[lo que queda](CodexBInicios5.csv) y se propaga la cota. La
exclusión es válida porque cualquier extensión conserva esos tritos.

**Al final.** Para una salida a d>22 cortar la palabra al impar
B+d−14. Tras un prefijo de longitud l, el sitio se escribe como
\(a+2^l z'\), donde \(z'\) son los tritos que aún quedan libres.
Para los 14 impares finales el perfil de fechas es
\(f_i=L_{d-14+i}-l,\ 1\le i\le14\). Se calcula, en el sitio
intermedio, la unión de restos legales por tiempo de primer cruce.
En el último nivel se cuentan sólo los restos nuevos. Si la misma
clase permite salir antes por otra ruta desde el corte, esa clase
no puede tener su primera salida global en d. El número \(Q(f)\)
que queda es independiente del prefijo a longitud fija, por ser
\(2^l\) una unidad módulo \(3^{14}\).

Con \(k=d-14\), el número de restos que salen **por primera vez**
en d queda acotado por
\[
             \sum_{L_k<l\le L_d-14} P_k(l) Q(f(l)).
\]
Puede quedar repetición entre prefijos, que sólo encarece la cota.
Los cortes inicial y final conservan su validez simultáneamente.
El [programa](CodexBDosExtremos5.py) verifica las uniones por dos
recorridos y prueba la misma cota contra los valores exactos a
17–22. En esos d se usa sólo el valor exacto en el saldo.
[Palabras y precios de salida](CodexBPorSalida5.csv). Por ejemplo,
con 524287, para d=22 hay 61276785 palabras, pero sólo 33039949
restos nuevos.

## 5. El resto infinito

Se resta de U la suma del `4 dividida por \(3^d\) para d>22 con
\(L_d\le290\). En el resto se permite sobrecontar por palabra.

* Para \(l\le62\), el número de palabras de primer cruce a d,
  por prefijo contado, se obtiene por recurrencia sobre longitud
  y peso. El segundo cálculo usa \(h_d=L_d-l\). Para \(h_d\ge d\)
  parte de \(\binom{h_d-1}{d-1}\) y descuenta las extensiones
  \(c_i\binom{h_d-h_i-1}{d-i-1}\) de cada primer cruce anterior i.
  Así obtiene \(c_d\). Para \(h_d<d\) vale cero. Ambos cálculos
  coinciden con el total del `4 antes de los descuentos.
* Se suman los \(c_d/3^d\) con \(290<L_d\le l+290\). Tras h pasos
  de continuación y d impares, la masa auxiliar es \(3^d/4^h\).
  Se distribuye entre los dos hijos en proporción \(1:3\).
  En una salida se tiene
  \[
          3^{-d}<\frac{3^{2(B-A)}}{4^{l-A}}\frac{3^d}{4^h}.
  \]
  Por tanto la masa que a \(h=290\) no ha cruzado, multiplicada
  por ese factor, cubre todas las salidas futuras. Se multiplica
  cada factura por \(N_l\).
* Para \(l>62\), cada hueco hasta una inversión impar es de longitud
  \(1+e+2j\) con \(e\in\{0,1\}\) determinado por las elecciones
  anteriores y \(j\ge0\). El último hueco está fijado por l. Así
  \(N_l\le\binom{\lfloor(l-B)/2\rfloor+B-1}{B-1}\), contando los
  primeros B−1 valores de j. Se multiplica por \(3^{2(B-A)}/4^{l-A}\).
  Separar longitudes pares e impares da dos series cuya razón de
  términos consecutivos está acotada por la primera razón, menor
  que uno. Se usa la suma geométrica correspondiente.

## 6. La ventana de enteros

Tomar \(k=2400,\ u'=1600,\ M=2^A3^{u'},\ X=2^{16}3^{u'}\).
Se cumplen \(2^k<2M,\ (k+1)M\le X,\ 2^k k<X\).
La subfamilia tiene \(X/(2^{16}3^{B-A})\) orígenes en la ventana.
Se recorre una cantidad entera de períodos de la criba de precio
a precisión \(u'\) dentro de esa subfamilia. El piso sin pase a
cualquier precisión vale en particular para este ensayo. Para el
techo, basta aplicar [PrecioNatural.cerrada](../../depuracion/fase4_20261218/lean/PrecioNatural.lean)
a precisión \(B-A+22\) y reloj \(\lfloor\log_2(2^A3^{B-A+22})\rfloor\).

Por [CodexBNatural.reparto](../CodexBNatural/CodexBNatural.lean),
de los que pasan la criba sin visita a W por precio se pierden a lo
sumo
\[
 (k-A+1)\left\lceil\frac{2X}{2^k}\right\rceil
    \sum_{2\cdot3^i\ge 2^k}\binom{k}{i}
\]
por menores con reloj libre. Se sobrecuenta el perfil binario
mirando sólo el peso final. El cociente por el tamaño de la
subfamilia en esa ventana es menor que \(10^{-16}\), descontado
ya en los pisos de `1. La cuenta de palabras usa únicamente
enteros y fracciones.

## 7. Repetición local

Con `lab` el laboratorio y `w` un directorio de trabajo del HP,
las tres órdenes reproducen la estimación, los cuatro ejemplos y la
deducción formal. Las dos primeras crean directorios nuevos.

```bash
c="$lab/codexB/CodexBQuinta"
bash "$c/CodexBRepetir5.sh" "$w/precios"
bash "$c/CodexBEnteros5.sh" "$w/enteros"
bash "$c/CodexBFormal5.sh" "$lab" ~/trabajoB/mathlib
```

[Registro del saldo](CodexBControl5.txt) · [Registro de enteros](CodexBPrueba5.txt)
· [Por longitud](CodexBPorPaso5.csv) · [Por peso](CodexBPorPeso5.csv)
· [Huellas](CodexBHuellas5.txt).
