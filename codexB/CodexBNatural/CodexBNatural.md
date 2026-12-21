# Codex B · Una ventana explícita para la primera reunión

20 de diciembre de 2026 · HP · [Reloj de Astra](../../depuracion/fase4_20261218/RELOJ_NATURAL.md) · [Cotas de partida](../CodexBInfinito/CodexBInfinito.md) · [Segundo recuento de Astra](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)

Raíz → padre \(P_r(t)=r+589824t,\ t\ge0\) → subfamilias de
373 bits y 387 tritos. Sea \(X=1007\cdot6^{389}\). En
\([X,2X)\) hay exactamente \(X/589824\) enteros de cada padre.
En los cinco de peso inicial 16, **más de 102 de cada mil millones**
de esos enteros esperan más de 389 pasos propios para su primera
reunión, si la tienen. Se deja completamente libre el reloj del
menor. El intervalo es muy grande, pero todos sus extremos y
constantes están dados.

**Prueba escrita y recuentos exactos externos**, con la deducción
finita formalizada bajo las hipótesis de recuento descritas en §4.
Unidades por mil millones del padre, cotas inferiores truncadas.

| Padre | Sólo con la reserva de B, H>389 en el intervalo | S a toda precisión al cruzar con F4-294 | H>389 en el intervalo tras el cruce |
|---:|---:|---:|---:|
| 65535 | 103,231905052005 | 105,285401146361 | 104,713235556041 |
| 262143 | 120,538737437393 | 123,502125341347 | 122,929959751028 |
| 327679 | 115,416454898965 | 117,769445399697 | 117,197279809378 |
| 458751 | 120,670059508195 | 122,868227388658 | 122,296061798338 |
| 524287 | 100,621898648689 | 102,808732368256 | 102,236566777937 |

[Salida con ambas variantes](CodexBIntervalo.txt). Para la unión de
los cinco, el mínimo relativo es **114,332353210800** por mil millones.
Se paga una sola vez la pérdida de §2, pues la inyectividad se
mantiene entre padres distintos. El resultado es una cota de espera.
No identifica un entero con espera infinita ni retira casillas.

## 1. El conjunto de partida

Sea \(T(z)=z/2\) en par y \((3z+1)/2\) en impar, también después
de 1. Denotar por \(w_i\) el peso de las primeras i paridades y por
\(H(x)\) el primer j tal que \(T^jx=T^dy\) para algún \(0<y<x\)
y algún \(d\ge0\), con valor infinito si no existe. Una reunión
anterior a n se prolonga hasta n. Poner
\[
        n=389,\quad u=389,\quad M=2^n3^u,\quad k=1005.
\]
El conjunto \(A_{n,u}\) de [F4-283](../../depuracion/fase4_20261218/RELOJ_NATURAL.md)
exige \(2^i\le3^{w_i(x)}\) para todo \(i\le n\) y ausencia de pase
directo con precisión u. El pase a \(T^n x\) usa un visitante de
peso \(p\le w_n(x)+u\) y reloj d con
\(2^d3^{w_n(x)}\le2^n3^p\), y exige inicio menor que x en empate.
La condición es periódica de período M. La selección alta con
bandas libres S implica esta condición, tomando la banda de índice cero.
Una cota para la medida de S a toda precisión sirve en particular
en la precisión u. El intervalo contiene 1007 períodos completos.

La primera columna usa [la reserva de B](../CodexBInfinito/CodexBFracciones.txt).
Para la segunda usamos (5) de [F4-294](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
con el **menor de dos mayorantes** en el término corto \(B'\).
Tanto [F4-290](../../depuracion/fase4_20261218/LIMITE_RELOJ.md) como
[la cuenta de B, §2](../CodexBInfinito/CodexBInfinito.md) parten de
la misma selección binaria, las mismas columnas de \(t\bmod3^{14}\)
y los mismos pares de desplazamiento no nulo para \(-10\le e\le16\).
Los cruces de 16 y de 26 bits dan dos cotas superiores sobre el
mismo conjunto de pérdidas. La cuenta de 26 bits es mejor en
327679 y 524287. El resto de (5) queda intacto. Se cotejan las
identidades con fracciones en [el programa](CodexBNatural.py) y
[el saldo de Astra](../../depuracion/fase4_20261218/evidencia/global/saldo.csv).
La tercera columna aplica la misma pérdida de §2 a esa nueva reserva.

## 2. Cuántos pueden tener un visitante muy tardío

Se verifican las cuatro desigualdades
\[
 n\le k,\qquad 2^k<2M,\qquad M(k+1)\le X,\qquad 2^k k<X.
\]
En \(A_{n,u}\cap[X,2X)\) los destinos \(Z=T^n x\) son distintos
por [PrecioNatural.inyectiva](../../depuracion/fase4_20261218/lean/PrecioNatural.lean).
Por el lema corta del mismo módulo, si \(H(x)\le n\), el menor
reloj d desde un menor positivo y hasta Z cumple \(d>k\). La ruta
de y se mantiene al menos en x desde el paso 1 hasta d. Pasar por
un sitio inferior permitiría acortar el reloj.

Sea \(N_k\) el número de palabras de k paridades que satisfacen
\(2^i\le2\cdot3^{w_i}\) en cada prefijo. Si \(0<z<2X\) y
\(T^i z\ge X\) desde el paso 1 al k, la palabra de z satisface
este perfil. En efecto, por [UltimosAltos.techo](../../depuracion/fase4_20261218/lean/UltimosAltos.lean),
\[
     2^i X\le2^iT^iz\le3^{w_i}(z+2i).
\]
Si \(2^i>2\cdot3^{w_i}\), la diferencia entera es al menos 1 y
\(2\cdot3^{w_i}i\le2^kk<X\), contradicción. A cada palabra le
corresponde un único resto de z módulo \(2^k\). Al prolongar una
palabra, sumar \(2^i\) al resto en la fecha i conserva sus paridades
previas y cambia la siguiente al añadir \(3^{w_i}\) a su destino.
Así hay a lo sumo \(\lceil 2X/2^k\rceil N_k=2950N_k\) candidatos z.

* Si desde Z se mantienen \(k-n\) pasos al menos en X, el propio x
  cumple el perfil, por la altura previa.
* En otro caso Z figura en la trayectoria de \(T^ky\) antes de
  bajar de X, a una distancia entre 1 y \(k-n\) pasos de la bajada.
  Para cada y hay como máximo \(k-n\) destinos así por
  [UltimosAltos.union](../../depuracion/fase4_20261218/lean/UltimosAltos.lean).
  El origen y cumple el perfil.

Por inyectividad, la pérdida total de enteros de \(A_{n,u}\) que
tienen \(H\le n\) es a lo sumo
\[
         (k-n+1)\,2950 N_k=617\cdot2950N_{1005}.
\]
Multiplicada por \(10^9\cdot589824/X\) da menos de
**0,572165590320**. No se trunca el recorrido del visitante al
paso k. Se cuenta su posible contribución a partir de allí.

## 3. Recuento y relación con la densidad

Sea \(f_i=\min\{w:2\cdot3^w\ge2^i\}\). El primer recuento
propaga las cantidades por peso y descarta los pesos inferiores
a \(f_i\). Para el segundo, el primer fallo en j sólo puede
ocurrir en peso \(v_j=f_j-1\), porque el piso sube en 0 o 1.
Con \(a_j\) palabras de primer fallo en j, resulta
\[
 a_j=\binom{j}{v_j}-\sum_{i<j}a_i\binom{j-i}{v_j-v_i},
 \qquad N_j=2N_{j-1}-a_j,\qquad N_0=1 .
\]
El valor es \(a_j=0\) para \(v_j<0\).
Ambos métodos coinciden en las 1006 longitudes. Se recorrieron
también los enteros directamente hasta longitud 16.

Para un n fijo, con u creciente y \(k=n+\lfloor u\log_2 3\rfloor\),
el argumento de §2 da pérdida de densidad arbitrariamente pequeña.
Primero se hace crecer X para cada u. Dividiendo por X, el límite
superior de la pérdida en \([X,2X)\) es a lo sumo
\(2(k-n+1)N_k/2^k\). Esta cota tiende a cero. En efecto
\(w_k\ge5(k-1)/8\) porque \(3^5<2^8\), y sumando \(2^{w_k}\)
en todas las palabras sale \(3^k\). Por tanto
\(N_k\le3^k\,2^{-5(k-1)/8}\), con \((3/2)^8<2^5\).
Para los filtros periódicos fijos las mismas cotas inferiores pasan
a densidad inferior sumando los intervalos obtenidos al partir
sucesivamente por la mitad. La existencia de la densidad y la
versión uniforme más fuerte son de [F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md).

En particular la columna central es también una cota inferior para
la densidad relativa de \(H>389\) en cada padre. En cada casilla
de 373 bits y b tritos con medida positiva de S a toda precisión,
una fracción \(2^{-(n-389)}\) de cada columna admitida prolonga
por unos hasta \(n\ge389\). S y la altura se mantienen. Así para
cada n fijo hay densidad relativa positiva con \(H>n\) en esa
casilla. El entero puede cambiar con n, como en [F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md).

## 4. Alcance del control formal

[CodexBNatural.lean](CodexBNatural.lean) verifica en Lean el perfil
necesario, la reducción a los dos conjuntos de §2, las desigualdades
numéricas y el paso a una lista de supervivientes. El teorema
naturales recibe una lista que cubre los residuos de perfil con
longitud acotada por el entero del recuento, y una lista sin
repetición de elementos de \(A_{389,389}\) en la ventana que alcanza
101,194 por mil millones de un padre. Concluye más de **100,621**
por mil millones en esa lista con \(H>389\). El módulo permite
usar cualquier procedencia de la lista. Los recuentos, su aplicación
a cada padre, el cruce y los decimales adicionales son externos.
[Compilación y axiomas](CodexBLean.txt).

```bash
lab="$HOME/lab_A"
dir="$lab/codexB/CodexBNatural"
python3 -I -B "$dir/CodexBNatural.py" \
    --saldo "$lab/depuracion/fase4_20261218/evidencia/global/saldo.csv"
ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 python3 -I -B "$dir/CodexBFormal.py" \
    --laboratorio "$lab" --temporal "$HOME/trabajoB"
```

Sin el argumento de saldo se reproduce la primera columna sola.
