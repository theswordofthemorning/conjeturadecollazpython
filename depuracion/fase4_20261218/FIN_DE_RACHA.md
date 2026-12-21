# Leonas y Perdices · El último impar del visitante

[Visitas de reloj libre](INTERVALO_VISITA.md) · [Un signo](UN_SIGNO.md) · [Último corte](CORTE_TERNARIO.md) · [Niveles](evidencia/racha/clasesRacha.csv)

En el mapa \(T(x)=x/2\) para par, \((3x+1)/2\) para impar, el reloj
sigue tras 1. Sean \(w_j(x)\) la cuenta de impares en los sitios
\(0,\ldots,j-1\), \(Z=T^j x\) y \(w=w_j(x)\). En las progresiones
positivas \(P_r(t)=r+589824t\), \(t\ge0\), fijamos los 373 bits
de \(t\) y entre \(b=0\) y 14 cifras ternarias. El paso que
corresponde a fecha \(j=389\) es \(2^j3^u\), con \(u=b+2\).
Se busca para cada miembro mayor que 1 un positivo menor con el
que se reúna a fechas libres.

## F4-256. Qué puede certificarse dentro de una casilla

En los 6800 mínimos de [F4-224](GIRO_MINIMO.md), estudiamos la
**casilla que contiene a cada mínimo**. Es una pregunta diferente
de la garantía uniforme sobre todas las casillas de cada padre.

En un prefijo binario de longitud \(j\), con \(w>0,\ 3\nmid Z\),
las tres filas son
\[
 (V,v)=(Z,w),\quad (\lfloor Z/3\rfloor,w-1),\quad
              (3Z+(Z\bmod3),w+1).
\]
Se llaman \(D,L,R\). Al aumentar \(x\) en \(2^j3^u q\), cada \(V\)
aumenta en \(3^{v+u}q\). Diremos que hay **pase** si algún
\(y\ge0,\ d\ge0,\ p=w_d(y)\) cumple
\[
   T^d y=V,\qquad p\le v+u,\qquad
   2^d3^v\le 2^j3^p,\qquad
   (2^d3^v=2^j3^p\ \Longrightarrow\ y<x).
\]
En pendiente estricta le concedemos al método incluso un visitante
que empiece demasiado alto. Para obtener una retirada efectiva
verificamos siempre positividad y orden en el menor representante
y los trasladamos. En las filas estudiadas \(V>0\).

El pase es invariante en la casilla. De ida, se aumenta \(y\) en
\(2^d3^{v+u-p}q\). De vuelta, si el visitante estuviera por debajo
de ese incremento, su imagen sería menor que \(3^{v+u}q\) por
[la cota estricta](lean/FranjaPalabras.lean). Se puede restar el
incremento. En igualdad de pendientes la diferencia con el origen
se mantiene. [PrecioLibre.clase](lean/PrecioLibre.lean).

**Cierre** significa \(D\) o los dos \(L,R\). Con visitantes positivos
menores se obtiene socio por [F4-236](UN_SIGNO.md). El cierre se
conserva en cada extensión binaria. En resto 2 los auxiliares avanzan
con el mismo bit que \(Z\). En resto 1 uno de ellos se reúne con
\(Z\) en el próximo paso, con los pesos efectivos ya igualados.
Si antes queda sólo un auxiliar, se conserva la prohibición de su
signo hasta consumirlo. Esta definición incluye cualquier reunión
directa elevable con ese presupuesto de tritos, aunque haya ocurrido
antes y aunque el reloj del socio sea mayor que el del origen.

La cuestión finita permite **cualquier número adicional de bits**,
manteniendo \(u\). Se puede elegir un árbol finito diferente por
casilla. Para retirarla han de cerrarse todas sus hojas. Si una hoja
lejana no tiene cierre, la persistencia impide que se haya cerrado
antes. Por la realización de [F4-243](RESERVA_SIGNO.md), cada
prolongación finita se da en esa misma casilla.

## F4-257. Cuándo termina de aportar la rama par

Si \(3^u<2^{u+c+1}\), todo pase cumple
\[
                          d+v\le j+p+c.                       \tag{1}
\]
Multiplicar el precio por \(3^{v+u-p}\ge 2^{v+u-p}\).
Con \(u\le16\) sirve \(c=9\).

Supongamos \(T^k y+1=3^k t\), con el último paso del visitante par.
Poner \(p=w_k(y)\) y \(U=2^k3^{k-p}t-y>0\), positivo por
\(3^p y\le 2^k T^k y\). Definir
\[
                 F(a)=a/2\ (a\text{ par}),\qquad
                 F(a)=(3a-1)/2\ (a\text{ impar}).
\]
Las rutas desde \(U\) por \(F\) y desde \(y\) por \(T\) comparten
sus \(k\) paridades. La suma de sus valores en el sitio \(i\) es
\(2^{k-i}3^{k-p+w_i(y)}t\). En particular \(F^k U=1\).
Como 1 es fijo y el último bit es cero, es la **primera** llegada.
Todos los sitios anteriores son distintos y mayores que 1.

Ordenar los \(p\) sitios impares \(a_i\) de esa ruta desde el menor.
Se tiene \(a_i\ge2i+1\) para \(i=1,\ldots,p\). Por la desigualdad
de Bernoulli,
\[
 \left(1-\frac1{3a_i}\right)^6\ge1-\frac2{a_i}
                    \ge\frac{2i-1}{2i+1}.
\]
Multiplicando y usando la expresión del último sitio se obtiene
\[
                3^{6p}U^6\le2^{6k}(2p+1).                    \tag{2}
\]
Si hay a lo sumo \(s\) pares y
\(2^{6(q+s)}(2q+1)<64\cdot3^{6q}\), resulta \(p<q\), pues
\(U\ge2\) y la desigualdad estricta persiste al subir \(q\).
Por tanto \(k<q+s\). El par \(q=263,\ s=153\) sirve, así que
**416 pasos** con ese presupuesto y divisibilidad ya son imposibles
si el último es par. La prueba se aplica también a un sufijo.

Tras \(n\ge1\) unos desde \(Z+1=2^n a\), los tres destinos más uno
son respectivamente \(3^n a,3^{n-1}a,3^{n+1}a\). Al partir de
\(j=389,\ w\ge246\), o de \(390,\ w\ge247\), vale (1) con
\(d-p\le153\) para todas las filas y para toda racha. Si \(n\ge417\),
el reloj del visitante es al menos 416. En efecto
\[
              (3/2)^d\ge 3^p/2^d\ge (3^v/2^j)(3/2)^n
                                   >(3/2)^{415},
\]
donde \(j,v\) son los valores **antes** de la racha. Aquí
\(2^{j+2}<3^{v+2}\) incluso para la fila izquierda.

Entonces el último paso ha de ser impar por (2) aplicada a los
últimos 416. Es la única preimagen impar, compartida con la fila
un paso antes. Se puede retirar ese paso de ambos lados sin cambiar
el precio. Al alargar la racha, **cada uno de los tres pases queda
fijo desde el uno 416**. Se trata de una cota suficiente. Para
cualquier presupuesto finito de pares se puede escoger \(q\)
suficientemente grande en (2).

[UltimoImpar](lean/UltimoImpar.lean) comprueba (2), la reflexión,
la condición sobre el último par y los números. [PrecioLibre](lean/PrecioLibre.lean)
comprueba (1) y el transporte. [FinDeRacha](lean/FinDeRacha.lean)
comprueba la conservación de cada fila a partir de esa divisibilidad,
las desigualdades de partida y la persistencia del cierre.
[Axiomas y reproducción](evidencia/racha/axiomas.txt).

## F4-258. Clasificación de los 6800 mínimos

Se probaron las filas de 389 y de 389 seguido de 416 unos. En cada
caso se fijó la columna de 14 tritos del mínimo. La invariancia
permite leer en el mismo representante los niveles inferiores.
Para \(b<14\), basta que \(p-v\le b+2\).

En los datos \(x\ge10^9\), \(v\le900\) y
\[
            x-2\le 2^j V/3^v\le x+1000 .
\]
Con \(-16\le v-p\le900\), se comprueba para la mayor
\(\lambda=2^{d-j}3^{v-p}<1\) que
\(\lambda(10^9+1000)<10^9\). Así, incluso si sólo se había exigido
ventaja en pendiente, todo pase tiene \(y\le 2^d V/3^p<x\).
Recíprocamente, se comprueba el precio en el primer visitante
encontrado, ordenando por \(p,d,-y\). Esto permite decidir también
la ausencia de pase por [la ventana de F4-250](INTERVALO_VISITA.md).

* [Un cálculo](control/prolongarVisitas.py) resuelve directamente la
  congruencia de la racha y busca las potencias por la ventana.
* [El otro](control/separarVisitas.py) fija un bit cada vez, separa
  las potencias por \(v-p\) y sigue las paridades por rachas.
  Para el visitante más corto con presupuesto dado y \(V\ge x\),
  \(2^d V/3^p\) está entre \(2x/3\) y \(x-1+p/3\). Las
  separaciones comprueban que basta probar el mayor reloj con
  \(\lambda\le1\) para cada \(p\) y que se puede omitir
  \(\lambda<2/3\). Se contrasta directamente el caso \(V<x\).

Las [13602 filas](evidencia/racha/visitas.sha256) coinciden en todos
los campos. [Control de la comparación](control/perfilRacha.py) y
[perfil de cada padre](evidencia/racha/perfilRacha.csv). Allí 15
indica ausencia hasta el nivel 14. El peso y el reloj del socio no
tienen un recuadro fijado de antemano. El peso máximo en cada fila
lo determina su precisión.

Hay dos excepciones a la coincidencia del **primer nivel de cierre**
entre 389 y la cola elegida.

* Para **138399**, en 389 hay \(R\) y \(Z\equiv4\bmod6\).
  Un uno daría \(D\). Elegir en cambio el bit 0 y luego 416 unos.
  Aun al nivel 14 faltan \(D,R\). En el perfil se guarda esta
  prolongación, indicada por la columna `cero`.
* Para **248511**, en 389 hay \(L\) y \(Z\equiv1\bmod6\).
  En el bit 0 eso da reunión y en el bit 1 hay ya \(L,R\) a
  fecha 390. Se retira la casilla entera incluso en binario.

Para todos los cierres iniciales se tiene \(x<2^{389}\) y se
comprobó el orden estricto. Para el caso adicional se usan los dos
bits posibles por separado. En los demás casos quedan hojas sin
cierre a toda profundidad por F4-257. El resultado es **exacto para
este criterio de árboles finitos** por las dos direcciones.

Tritos \(b\) | Sólo D en 389 | Cierre en 389 | Con cualquier prolongación finita | Siguen abiertos
---:|---:|---:|---:|---:
0 | 644 | 657 | 658 | 6142
2 | 906 | 918 | 919 | 5881
7 | 1215 | 1227 | 1228 | 5572
12 | 1344 | 1356 | 1357 | 5443
14 | 1361 | 1373 | 1374 | 5426

[Los quince niveles](evidencia/racha/clasesRacha.csv). Estos números
son recuentos externos sobre una casilla por padre. Cada mínimo
individual baja de hecho por [F4-224](GIRO_MINIMO.md). La cola de
unos permite cambiar el entero en cada prolongación. Exigirle
infinitos unos a un mismo positivo requeriría que \(Z+1\) fuera
divisible por toda potencia de 2.

## F4-259. Saldo nuevo después de F4-255

Al nivel de la primera certificación de cada una de las 1374
casillas, se reconocen primero 162 por familias de F4-229 y F4-252,
luego 4 por parejas, 807 por la fila de 16 o 34 con el signo
correspondiente y 399 por las pruebas internas de diez cifras.
Quedan las siguientes dos familias para todo \(q\ge0\).

* \(652644807919+2^{389}q\) en la cabecera de 423151. En \(q=0\),
  los visitantes a \(L,R\) de 389 son 541570147367 y 500323321703,
  de relojes 2 y 32, pesos 2 y 23.
* \(142411890281151+2^{389}q\) en la cabecera de 248511. Con \(q\)
  impar se usa la izquierda en 389. Con \(q\) par, los visitantes
  a \(L,R\) de 390 salen de 132946406535663 y 122821001212671,
  de relojes 0 y 30, pesos 0 y 21.

[DosCierres](lean/DosCierres.lean) lo prueba para todo \(q\) en
ambas familias, incluidos el orden y la legitimidad de la reunión.
[El descuento](control/saldoRacha.py) y [el contraste](control/contrastarRacha.py)
verifican las máscaras de las ocho extensiones anteriores hasta
392. Sus valores son 170 y 21, numerando con el bit \(i\) el
origen \(x+2^{389}i\), \(0\le i<8\). Las dos familias tenían el
signo 1 desde las fechas 18 y 20, respectivamente. En cada padre
correspondiente se retiran las columnas sin \(D,R\) en 16.
No se solapan con los prefijos de parejas ni con las visitas
anteriores de los mínimos.

Mejoran diez padres, cinco por cabecera. Se retiran **10 casillas
binarias y 42244141 mixtas** a 14 cifras. No cambia el peor padre
en ningún nivel. [Descuento por padre](evidencia/racha/saldoRacha.csv) ·
[Unión externa](evidencia/racha/unionRacha.csv).

### Repetición

Desde la carpeta de fase 4 ejecutar `bash control/comprobarRacha.sh visitas`
y `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarRacha.sh formal`.
Para conservar las cuatro entradas del saldo, indicar una carpeta
nueva con `F4_PUERTO=/tmp/corte255 bash control/comprobarCorte.sh todo 4`
o usar la misma variable con la modalidad `desde68`. Después ejecutar
`bash control/comprobarRacha.sh saldo /tmp/corte255`.
