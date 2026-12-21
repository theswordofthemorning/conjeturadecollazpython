# Leonas y Perdices · Todos tienen socio y ninguna fecha común basta

[Estado](ESTADO.md) · [Reloj en los naturales](RELOJ_NATURAL.md) ·
[Primeros sin cierre](MINIMOS_ABIERTOS.md) · [Plazos por padre](evidencia/dobles/primeroH.csv)

Usamos \(T(x)=x/2\) para par y \(T(x)=(3x+1)/2\) para impar sin
detenernos en 1. El peso \(w_j(x)\) cuenta impares en las posiciones
0 a \(j-1\). En los 6800 padres \(P_r(t)=r+589824t,\ t\ge0\),
la casilla de \(t\) fija ese parámetro módulo \(2^K3^b\).
Para \(K=373,\ b=0,\ldots,14\) se tienen estos resultados.

* En **catorce familias** ya cubiertas, todos los miembros tienen
  socio menor y la primera fecha del origen **no tiene cota común**,
  aun dejando libre la fecha del socio. Hay una fórmula para la
  densidad de cada espera grande. En otras tres la mejor fecha
  común es exactamente 390.
* El primer parámetro cuya casilla tiene esperas sin cota se
  encuentra **antes** del primer hueco de la unión en
  [183 de las 102000 entradas](evidencia/dobles/cambios.csv).
  En las demás coincide. Para todas las casillas anteriores a
  este nuevo mínimo basta la fecha 390.
* El primer parámetro cuya casilla alcanza el orden máximo de
  densidad de espera de F4-288 coincide con el primer hueco de
  la unión en **las 102000 entradas**. El primer aumento común
  a partir de 373 para ambos mínimos sigue siendo a 672 bits.

La espera es
\[
 H(x)=\min\{j\ge0:\exists\,0<y<x,\ d\ge0,\ T^d y=T^j x\},
 \qquad \min\varnothing=+\infty.
\]
Un encuentro a una fecha cualquiera se prolonga a todas las
posteriores. Tener \(H(x)>n\) equivale a la ausencia de visita
a \(T^n x\) de cualquier positivo menor. En particular, demostrar
que hay fechas arbitrariamente grandes para enteros distintos
no produce un contraejemplo a Collatz.

## F4-296. Dos comportamientos de las mismas visitas

Sea \(J\) una fecha con \(Z=T^Jx,\ W=w_J(x)>0,\ 3^W>2^J\).
Trabajamos en una progresión de paso \(2^J3^u\) con \(u\ge2\).
Las visitas son las de [F4-236](UN_SIGNO.md) a
\(L=\lfloor Z/3\rfloor\) y \(R=3Z+(Z\bmod3)\). Si se dispone
de ambas, con socios positivos menores, al encontrar un sitio de
resto 1 módulo 3 se puede reunir el origen en el paso siguiente.

En el ejemplo de 423151, \(Z\equiv1\bmod3\) a fecha 389.
En la rama de 248511 cubierta a fecha 390, el nuevo resto es 2.
En este segundo caso, si \(a=v_2(Z+1)\), se consumen exactamente
\(a\) unos antes de pasar por un par. Entonces se llega por primera
vez al resto 1. La fecha prometida es \(J+a+2\). El que \(a\)
pueda crecer sin límite todavía deja la posibilidad de que otros
visitantes se adelanten siempre.

## F4-297 y F4-298. Las llegadas que sí se pueden adelantar

Sea \(F(M)=M/2\) para par y \(F(M)=(3M-1)/2\) para impar.
Sea \(\mathcal E_n\) el conjunto de pares \((h,M)\) tales que
\(F^n M=1\) y se cuentan **exactamente \(h\) pares** en los
\(n\) pasos. Entonces \(1\le M\le2^h\), y \(M=1\) exige \(h=0\).
Las \(\mathcal E_n\) crecen por inclusión, pues \(F(1)=1\).

Se entiende por pase el de [F4-256](FIN_DE_RACHA.md). En un
destino \(V\) con peso efectivo \(v\), se pide
\(T^d y=V,\ p=w_d(y)\le v+u,\ 2^d3^v\le2^J3^p\), más \(y<x\)
en empate. **Tras \(n\) unos hay pase directo si y sólo si**
antes de la racha había pase a alguno de los
\[
     V=3^h(Z+1)-M,\quad v=W+h,\quad (h,M)\in\mathcal E_n.          \tag{1}
\]

Para verlo, mientras \(Z\) sea impar se tiene \(V\bmod2=M\bmod2\).
Al aplicar \(T\) a ambos, \(M\) se cambia por \(F(M)\) y el
índice \(h\) disminuye en uno sólo en el caso par. El precio y
el exceso de impares del visitante no cambian. Para retroceder un
paso, un visitante al nuevo destino tiene reloj positivo por
\(3^{W+1}>2^{J+1}\). Usar su última paridad, la preimagen de
[F4-261](CEROS_AISLADOS.md) y la identidad anterior. Así se
recuperan exactamente los pases de (1). El paso base es
\((0,1)\). El rango de \(M\) también se deduce recorriendo la
palabra hacia atrás, pues sólo al invertir el paso par se aumenta
el tamaño y como mucho se duplica.

[Contraste](control/reflejarUnos.py) de la inversión de \(T\) y
el avance de \(F\), con \(Z+1=2^n a\) para cinco valores de \(a\)
y \(0\le n\le20\). Coinciden las listas, de
[733 pares en la última fila](evidencia/dobles/reflejo.csv).
[ReflejoUnos](lean/ReflejoUnos.lean) demuestra el rango y la
equivalencia para todas las longitudes.

**El primer cero.** Si \(Z\equiv2\bmod3,\ a=v_2(Z+1)\ge2\)
y \(Z\ge x\), al final de los unos se tiene \(U=T^a Z\ge2x\).
El sitio \(U/2\) de resto 1 módulo 3 no tiene preimagen impar.
Por tanto una visita desde un menor a \(U/2\) ha pasado por \(U\),
incluso con reloj libre. Si además había visitas a ambos auxiliares,
\[
              H(x)>J+a\quad\Longleftrightarrow\quad
                            H(x)=J+a+2 .                        \tag{2}
\]
[RelojDoble](lean/RelojDoble.lean) comprueba las dos visitas de
salida, la fecha de selección y el paso por el par.

## F4-299. Medir el conjunto de tritos que resiste

En cada una de las [17 filas](evidencia/dobles/familias.csv) se
ha comprobado en el núcleo la elevación de ambos auxiliares para
\(x=x_0+2^J q,\ q\ge0\), con el resto y el orden de los sitios.
Para 248511, \(J=390\) y esto cubre el bit impar después de 389.
El otro bit se reúne en 390 por la visita a la izquierda de
[F4-259](FIN_DE_RACHA.md). Las otras filas tienen \(J=389\).
En el cálculo ternario se usa \(x=x_0+2^J3^u q,\ u=2+b\).
En 535551 sólo interesan \(b=0,1\), pues en el nivel 2 ya
hay visita directa a fecha 389.

Para cada \(n\), denotar por \(\sigma_n\) la medida uniforme de
Haar de los tritos de \(q\) sin pase a (1) **a ninguna precisión**
\(u'\ge u\). El pase a precisión finita depende únicamente de
la columna, por transporte y por el peso \(W+h\). Se tiene
\(\sigma_n\downarrow\sigma_\infty\).

En las catorce filas de resto 2 se prohíben para el control
\(h=0,\ M=1\) y **todas** las bandas con \(h>0,\ 2\le M\le2^h\).
Es suficiente para (1) a toda longitud. El destino \(R\) que se
usó para cubrir la casilla es precisamente \(h=1,\ M=1\) y no
se debe cobrar. En las tres de resto 1 se controla sólo \(h=0\).
En éstas buscamos \(\sigma_0\).

A la máxima precisión de cada fila,
[el primer cálculo](control/centrosDobles.py) prueba la ausencia
de pase directo al cabo de 416 unos en resto 2. Por F4-257
esto basta para todos los \(n\). En resto 1 se comprueba la ausencia
de directo en \(J\). [El segundo](control/contrastarDobles.py) prueba
la condición suficiente en las bandas mismas mediante la ventana de
F4-271, con las separaciones de potencias de esa prueba. La ventana
sigue siendo válida porque se escoge el visitante más corto **al
mismo destino**. Al bajar la precisión las ausencias persisten.

### Tramos de visitante que necesitan más tritos

Se adapta el [corte de centros de Codex B](../../codexB/CodexBCentros/CodexBCentros.md).
Si se descubre un pase nuevo en alguna precisión, en la inversión
desde su destino se corta en el impar número \(W+h+u\).
El tramo restante hacia el destino empieza en un impar \(y+2^d q\),
dura \(d\) pasos y contiene \(p=W+h+u\) impares. Por transporte,
\(y>0\) y se estudia con el destino en \(q=0\). El precio
\(\lambda=2^{d-J}3^{-u}\) es mayor que uno, pues si fuese menor
habría pase a la precisión inicial y la igualdad es imposible.
Por la misma razón cada sufijo tiene precio al menos uno. Es
decir, \(R_i=2^i3^{-w_i(y)}\le\lambda\) en todo el tramo.

Poner \(c=2^dT^d y/3^p-y\). Vale \(3c\le p\lambda\) por
la suma de \(R_i/3\) sobre impares. En los pares \(R_i\le\lambda/2\).
Por los incrementos de \(R_i\), \(2c\le2+(d-p)\lambda\).
Por tanto \(5c\le2+d\lambda\). Como \(2^J<3^W,\ M\le2^h\),
\[
       0\le\left\lfloor\frac{2^d(Z+1)}{3^{W+u}}\right\rfloor-y
                          \le (d+7)\lambda/5 .                 \tag{3}
\]
Cada \(y\) da a lo sumo un \(h\) por el peso de su ruta. Para
\(d=J+\lfloor u\log_2 3\rfloor+1+i,\ 0\le i<10\) se enumeran
los impares de (3), se controla \(R_i\) en todos los pasos y se
verifican los destinos exigidos. La primera cuenta avanza por
bloques de doce bits y repasa los aciertos. La segunda salta
rachas de paridad y exige el piso al final de las rachas pares.

Cada continuación inversa debe cruzar el precio uno, contando
también el empate. Los tritos de \(q\) siguen uniformes antes
de empezar esa continuación, pues \(2^d\) es unidad módulo 3.
Usamos la [recurrencia de B](../../codexB/CodexBPlazo/CodexBPlazo.md)
hasta 48 pasos y la [cota cuadrática](lean/ColaInversa.lean)
en adelante. El coste \(C_l(\lambda)\) se toma igual a 1 para
\(\lambda\le1\), y para \(\lambda>1\) se usa
\[
 C_0(\lambda)=\lambda^{-2},\qquad
 C_{l+1}(\lambda)=C_l(2\lambda)+C_l(2\lambda/3)/3.
\]
Una inversión impar cuesta un trito y restablece la uniformidad.
Al llegar a \(i=10\), con \(d,\lambda\) de ese nivel, cada
nivel que sigue, incluido éste, tiene a lo sumo
\(1+(d+7)\lambda/10\) centros impares con los valores del nivel.
La suma geométrica de sus costes cuadráticos es a lo sumo
\(4/(3\lambda^2)+(d+8)/(5\lambda)\).

Se comparan los centros completos y la recurrencia hacia atrás con
las multiplicidades por peso hacia adelante. Los
[242 saldos racionales](evidencia/dobles/costes.csv) y
[44908 centros](evidencia/dobles/centros.sha256) incluyen
197 columnas de resto 2 y 45 de resto 1. En las primeras,
\(\sigma_\infty>0{,}302695691\). En las segundas,
\(\sigma_0>0{,}763985996\).


## F4-300. Ley de las fechas en los enteros

Se usa la densidad natural relativa en cada progresión
\(x=x_0+2^J3^u q\). Por [F4-288](RELOJ_NATURAL.md), en una
palabra de paridades fijada hasta cualquier fecha \(k\), la densidad
relativa con \(H>k\) es la medida de los tritos sin pase directo
a ninguna precisión. En efecto un fallo de altura daría ya un pase
de reloj cero que se prolongaría. Puede fijarse un bit futuro
adicional sin cambiar la medida en los tritos. Se usa el límite
de las condiciones finitas, sin suponer ninguna independencia de
las visitas de relojes largos en los enteros.

En resto 1, ya se tiene \(H\le390\) para todos los miembros y
la densidad con \(H=390\) es \(\sigma_0\). Esto prueba la
optimalidad en 76539, 392191 y 423151.

En resto 2 se tiene \(H\le J+a+2\) en cada entero. Para \(n\ge3\),
\[
 \Pr(H>J+n)=2^{-n}(\sigma_n+\sigma_{n-1}),\qquad
 \Pr(H=J+n)\ \sim\ \Pr(H>J+n)\ \sim\ 2\sigma_\infty 2^{-n}.     \tag{4}
\]
En efecto, para superar \(J+n\) sólo caben \(a\ge n\) o \(a=n-1\).
La primera palabra tiene \(n\) unos. La segunda tiene \(n-1\)
unos y el primer cero. Su última visita equivale a la del sitio
anterior por (2). Cada palabra tiene masa binaria \(2^{-n}\).
Aplicar (1) y restar dos colas consecutivas. En particular,
condicionado a \(a\ge2\) **con valor exacto fijado**, la fracción
que espera hasta \(J+a+2\) es \(\sigma_a\), siempre mayor que
0,302695691. El resto puede tener otra llegada antes. En 248511
la prolongación a \(J=390\) representa la mitad de la casilla
original. Para ésta se divide la cola de (4) por dos.

La afirmación se puede llevar a intervalos crecientes. Escribir
\(L=\lfloor\log_2 X\rfloor\) y
\(\beta=H_2(\log_3 2)=0{,}949955527\ldots\). En \([X,2X)\), para
\[
 n=\left\lfloor(1-\beta)L+\tfrac12\log_2 L\right\rfloor-C
\]
con un entero \(C\) suficientemente grande, hay
\(\gg X2^{-n}\) miembros con primera reunión en \(J+n\).
En efecto el error de F4-288 en las dos fechas es
\(O(X2^{-(1-\beta)L}/\sqrt L)\). Se absorbe en el término
principal de (4) eligiendo \(C\) una sola vez en la lista finita.
No se ha calculado \(C\). El límite de densidad y este último
paso son escritos.

## F4-301. Qué da un rechazo del signo

[PlazoSigno](lean/PlazoSigno.lean) prueba que, en una casilla
rechazada por la criba de [F4-57](CEROS.md) a fecha \(j=16+K\le688\),
cada \(x>999j\) satisface **\(H(x)\le j\)**. Usar el pase de
[MinimoAbierto.falla](lean/MinimoAbierto.lean) con \(u=0\). Si
\(2^d3^W<2^j3^p\) con \(p\le W\), entonces \(d\le j\) y
\[
      1000\cdot2^d3^W\le999\cdot2^j3^p .
\]
Se verifican las potencias vecinas en el núcleo para cada diferencia
de fechas entre 1 y 688. Con altura hasta el paso anterior,
\(2^jT^j x\le3^W(x+j)\) basta para que el visitante sea menor.
En empate ya se tenía el orden. Un fallo de altura anterior da
un visitante en su propia fecha y éste se prolonga.
En \(t=0\) se comprueban directamente los 6800 representantes,
que descienden en 167 pasos o menos.

## F4-302. Los dos primeros parámetros

Para cada casilla \(P\), escribir \(D_P(n)\) para la densidad
relativa con \(H>n\) y \(F_0(n)=2^{-(1-\beta)n}(n+1)^{-3/2}\).
Definir

* \(m^H_{r,b}(K)\), el menor \(t\) con \(\sup_{x\in P}H(x)=\infty\).
* \(m^\rho_{r,b}(K)\), el menor \(t\) con \(D_P(n)\asymp_P F_0(n)\).

El orden superior \(O_P(F_0(n))\) siempre vale por F4-288.
Los mínimos existen. Para el segundo basta la reserva de F4-265
y F4-288 dentro de una subclase de los bits y tritos fijados
para cada padre. Elegir una rama hasta un extremo construido
más allá de \(16+K\) y una columna con intersección ternaria
positiva, que existe por partición finita. Su casilla anterior
tiene entonces una cota inferior del mismo orden. El primero
existe por la misma razón. Ambas propiedades pasan de una
subclase a la clase que la contiene. Los mínimos no disminuyen
al afinar.

### Prueba de la clasificación

Se parte de \(m^*_{r,b}(373)\) en [F4-275](MINIMOS_ABIERTOS.md).
Por [F4-282](SALDO_MINIMOS.md) es el primer hueco de la unión
vigente. [Codex B](../../codexB/CodexBPlazo/CodexBPlazo.md)
certificó en cada mínimo una prolongación con un conjunto de
tritos de medida positiva libre de **todas** las bandas en
todas las precisiones. Se reprodujeron sus comprobaciones en
directorio separado. Se usaron los 6142 certificados de mínimos
de [Centros](../../codexB/CodexBCentros/CodexBCentros.md),
los 1502 nuevos de Plazo y el testigo de fecha 687. En el
[control de las entradas](control/minimosEspera.py) se recuperó
el origen por búsqueda en cada pequeño período binario. Al
recalcular todos los costes con la recurrencia de diez pasos queda
más de 0,018840541 en la columna elegida. F4-288 en la subclase
da \(D_P(n)\asymp_P F_0(n)\) y \(\sup H=\infty\).

Para los \(t\) anteriores al mínimo de F4-275, distinguir tres casos.

1. El signo se rechaza. Por F4-301 basta 389, pues \(t>0\) ya da
   \(x\ge589824\) y para el único posible miembro pequeño se
   comprobó el descenso.
2. El signo se conserva y hay pase directo al nivel declarado.
   Los representantes de F4-258 y F4-280 tienen visita de un
   positivo menor, que se eleva con el precio. Basta 389.
3. El signo se conserva y se usan los dos auxiliares, incluido
   248511 con su división en dos. Son exactamente los casos de
   la tabla precedente que están antes del mínimo. En resto 1
   basta 390 y esa fecha es óptima. En resto 2 la espera no tiene
   cota común. Toda la lista tiene \(D_P(n)=O_P(2^{-n})\)
   por (4) o por la fecha tope.

Con ello \(m^\rho=m^*\) en las 102000 entradas. Para \(m^H\),
tomar el menor entre \(m^*\) y los \(t\) del resto 2 aplicables.
Hay 197 casos disponibles. En 140103 los cuatro primeros niveles
y en 402075 los diez primeros ya tenían un hueco anterior.
Quedan **183 cambios**. En cada nivel, para todos los parámetros
anteriores a \(m^H\) en los 6800 padres el plazo 390 es justo,
pues se incluyen las tres familias de resto 1.

| \(b\) | \(m^H\) sube frente al signo | \(m^H<m^*\) | Suma de los \(m^H\) | Mayor \(m^H\) |
|---:|---:|---:|---:|---:|
| 0 | 647 | 12 | 436618681025 | 919960832 |
| 14 | 1364 | 13 | 493080139444 | 1400105890 |

[Todos los niveles](evidencia/dobles/resumen.csv).
El [otro cálculo](control/contrastarEspera.py) recorre los 8704
candidatos y sus dos bits posibles hasta 390, invierte hasta el
presupuesto de impares de la precisión máxima y traslada al
menor representante de cada rama en el primer nivel que sirve.
Se verifican el orden y las dos trayectorias. El primer candidato
para el que esta pareja de visitas no basta coincide en cada
entrada con \(m^H\). La ausencia de una pareja de peso limitado
por sí sola no demuestra el resultado. La prueba requiere (4)
o la reserva de todas las bandas.

### Aumento común

A fecha 688 todos los candidatos de ambos cuadros están
rechazados por signo, según los [plazos de F4-275](evidencia/siguientes/plazos.csv)
y el control de cada fila. En esos candidatos \(x>999\cdot688\).
F4-301 da plazo común, y los parámetros anteriores a cada mínimo
no pueden adquirir la propiedad al afinar. En el otro sentido,
para \(r=287983,\ t=22345527\), se tienen ambos mínimos a todos
los niveles. A fecha 687 sigue la reserva a toda precisión de
Codex B y, por F4-288, ambas propiedades. Queda probado que
**672 es el primer \(K\ge373\) de aumento simultáneo** en cada
cuadro, incluso por nivel.

Este diagnóstico no amplía el corte de la garantía porcentual.
El crecimiento sin límite de todos los \(m^H\) equivaldría a
Collatz. Si todos los enteros llegan a 1, cada uno mayor que 1
tiene un descenso que se eleva a toda su casilla al fijar suficientes
bits. En sentido contrario, un mínimo de componente distinto de 1
tendría \(H=\infty\) y quedaría en uno de los 6800 padres, acotando
su mínimo. El argumento no prueba ese crecimiento.

### Reproducción

La ley de densidades y el ensamblaje de los mínimos son pruebas
escritas con recuentos externos. [Lean y leanchecker](evidencia/dobles/axiomas.txt)
comprueban las implicaciones finitas citadas y las 17 familias de
visitas por [generación de sus enunciados](control/formalDobles.py).
El control `previos` reproduce los dos programas de B y requiere
GMP con cabeceras de C++. Todos escriben en directorios temporales.

```bash
bash control/comprobarDobles.sh previos
bash control/comprobarDobles.sh datos
bash control/comprobarDobles.sh formal
```
