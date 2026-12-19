# Ratón y Leonas · Una llegada en la progresión elegida

[Cuenta de Banthia y mejora](CUENTA.md) · [Lectura de dos pasos](RETIRO_FINITO.md) · [Entrada corta](CUATRO_QUINTOS.md) · [Controles](CONTROL.md)

En positivos, \(C\) es el mapa clásico, \(T\) divide el par por dos y
toma \((3x+1)/2\) en el impar. \(S\) acelera de impar a impar quitando
todos los factores de dos de \(3x+1\). Los relojes continúan después de
1. Un entero cumple ambos plazos si visita 1 por \(C\) y si su parte
impar visita 1 por \(S\) en a lo sumo
\(\lfloor10{,}42818\ln x\rfloor,\lfloor3{,}47606\ln x\rfloor\)
respectivamente. Se usa **el mismo** \(x\) en los dos logaritmos.

## De la banda a un padre

Sea \(A(X)\) el número de impares en \(X/3<y<X\) que cumplen ambos
plazos. El punto de partida es \(X\le2^L A(X)\) para todo \(X\ge512\)
y un entero \(L\ge9\). Se toma \(L=405924\) con [la cuenta](CUENTA.md).
Para **cada** uno de los 6800 padres \(r\) y todo \(N\ge0\) hay al menos

\[
 \left\lfloor N/2^{L+K}\right\rfloor
\]

índices \(0\le i<N\) tales que \(589824i+r\) cumple ambos plazos.
El término \(K\) depende sólo del número \(w\) de impares en los 16
primeros pasos de T. Las tablas de Banthia se aplican después de esos
16 pasos. \(D\) es su longitud, \(R\) el peso y \(P\) el número de
cifras ternarias libres del antecesor. La última columna incluye los 16
pasos iniciales. Es la fecha de la visita al destino prefijado por T.

| \(w\) | Padres | \(D\) | \(R\) | \(P\) | \(K\) | Fecha |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 2625 | 241 | 12 | 15 | 203 | 257 |
| 12 | 2465 | 241 | 12 | 15 | 201 | 257 |
| 13 | 1250 | 241 | 12 | 15 | 200 | 257 |
| 14 | 385 | 935 | 9 | 18 | 897 | 951 |
| 15 | 70 | 935 | 9 | 18 | 895 | 951 |
| 16 | 5 | 935 | 9 | 18 | 894 | 951 |

En los demás restos con \(w\le10\) basta \(K=220\). [SeisPesos](lean/SeisPesos.lean)
prueba los ajustes y la transferencia a cada padre. En particular, el
primer grupo usa una tabla de 241 pasos en 6340 padres y el segundo
una de 935 en los otros 460. Es un piso positivo para \(N\) grande
en cada progresión. Un solo miembro que fuese mínimo distinto de 1
bastaría para impedir el retiro de su padre.

## La propiedad que hace posible el traslado

`Cabe M r d K` de [AjustePadres](lean/AjustePadres.lean) dice que
para cada entero \(x>0\) primo con 3 existe un índice \(i\ge0\) con

\[
 2i\le 2^K x,\quad T^d(Mi+r)=x,\quad
 \exists b\ge0,\quad d\le2b,\quad 2^b x\le Mi+r .
\]

Los parámetros \(M,r,d,K\) son comunes a todos los destinos.
Para \(M=2^j3^a\), una palabra con \(R\) impares entre \(D\) pasos
satisface \(2^D x=3^R t+A\), donde \(A\) es el numerador de los
sumandos independientes. Se impone
\(A\equiv 2^D x-3^R C_0\bmod 3^{P+R}\) con \(C_0=T^j r\).
La cobertura `Full` de Banthia proporciona esa palabra, pues el
resto objetivo es unidad si \(R>0\).
[RestoElegido](lean/RestoElegido.lean) obtiene \(t\equiv C_0\bmod3^P\),
\(T^D t=x\) y \(2^{D-2R}x\le t\le2^D x/3^R\).
Si \(w=w_j(r)\), \(P\ge a+w\) y \(r<2^{D-2R-j}\), se escribe
\(t=C_0+3^{a+w}i\). Entonces \(T^j(Mi+r)=t\).
Tomar \(b=D-2R-j\) y elegir \(K\) con

\[
 4R+3j\le D,\qquad 2^{D+1}\le2^K3^{R+a+w}.
\]

Esto prueba las tres cotas de `Cabe`.

Para cada impar \(y\) de la banda, usar \(x=Ty\), que es unidad,
\(y\le x\le2y\). El índice elegido satisface \(i\le2^K y\).
Dos \(y\) distintos no pueden dar el mismo índice porque la fecha
\(d=D+j\) es común y T es inyectiva en impares. El prefijo añade
a lo sumo \(2d\) pasos clásicos y \(d\) acelerados. El incremento del
logaritmo es al menos \(b\ln2\), suficiente para conservar los dos
plazos, incluso con coeficientes 6 y 3. Tomar \(X=\lceil N/2^K\rceil\).
Si el piso final es positivo, \(X\ge512\) y todos los índices caen
antes de \(N\). [PrefijoRapido](lean/PrefijoRapido.lean) y
[la inyección](lean/InyeccionDirecta.lean) formalizan el argumento.

## Un paso que incluya otros primos

[PlazoGeneral](lean/PlazoGeneral.lean) da, para todo \(M>0\), una
misma fecha \(12M^2+j\), con \(j<M\), y \(K=12M^2\) para todos los
\(0\le r<2^{7M^2}\). Esto incluye todos los restos reducidos y el cero.
Se obtiene el mismo piso \(\lfloor N/2^{L+K}\rfloor\) en esos casos.

La construcción permite comprobar en qué punto interviene cada primo.

1. Factorizar \(M=2^j3^a m\), \(\gcd(m,6)=1\).
   Sean \(P=a+j,\ t=\varphi(m),\ h=v_3(t),\ J=P+h,\ Q=J+1\).
   Se usan \(R=J+m\) marcas en bloques de longitud \(B=6\cdot3^P t\).
   [AnchoMixto](lean/AnchoMixto.lean) y [PrecioMixto](lean/PrecioMixto.lean)
   dan \(1\le R\le2M\) y \(RB+2\cdot3^J\le12M^2\).
2. En cada bloque se sitúa una marca con desplazamiento 0 o 1.
   Las primeras \(Q\) se fijan en 0 para formar la semilla
   \(1+3+\cdots+3^{Q-1}\). Con \(p\) marcas previas, la siguiente
   aporta \(3^p\) o \(2\cdot3^p\) módulo \(m\). El conjunto cubierto
   crece al menos en un resto mientras quede alguno, porque la
   diferencia genera todo el grupo aditivo. Las \(m-1\) decisiones
   siguientes bastan. [SumaLateral](lean/SumaLateral.lean) y
   [TodosLosRestos](lean/TodosLosRestos.lean).
3. El desplazamiento adicional de una marca es múltiplo del período
   \(t\) y conserva los \(Q\) dígitos bajos requeridos. La elección
   módulo \(2\cdot3^Q\) ajusta la siguiente cifra ternaria. El orden
   de 2 módulo \(3^Q\) es \(2\cdot3^{Q-1}\), y \(3^Q\nmid t\).
   El mínimo común múltiplo que necesita la corrección cabe en el
   bloque. [GiroTernario](lean/GiroTernario.lean),
   [AjusteTrit](lean/AjusteTrit.lean) y [MargenTernario](lean/MargenTernario.lean).
4. Un desplazamiento común inferior a \(2\cdot3^J\) lleva la semilla
   a la unidad ternaria pedida. Se completa con ceros hasta \(D=12M^2\).
   Se obtiene el numerador pedido módulo \(m3^{P+R}\). La igualdad
   entera \(2^D x=3^R t'+A\) da \(t'\equiv T^j r\bmod m3^P\).
   Al quitar \(m3^{a+w}\) de la diferencia queda el índice buscado.
   [CabeceraMixta](lean/CabeceraMixta.lean),
   [IgualdadReceptora](lean/IgualdadReceptora.lean) y
   [CualquierModulo](lean/CualquierModulo.lean).

## También se pueden trasladar respuestas

Con \(R_X=\lfloor(3X+1)/2\rfloor,\ X>0,\ X<2^{19+q}\), tomar
\(N\ge2^{K+840164}R_X\). Para cada mínimo \(m\le X\) la cuenta
de [Tronco](TRONCO.md) y `Cabe` implican

\[
 N\ \le\ 2^{K+423509}R_X
 \ \#\{0\le i<N:\ D_q(Mi+r)=m\}.
\]

En la banda de partida \(y>3m+1\). Si el
[lector](RETIRO_FINITO.md) devuelve \(m\) al comparar con a lo sumo
dos pasos de \(m\), el encuentro está después del paso de \(y\) a
\(Ty\). El nuevo prefijo cabe en el reloj del lector. Por minimalidad
ningún candidato menor puede ganar. [ReleerMinimo](lean/ReleerMinimo.lean),
[CensoTrasladado](lean/CensoTrasladado.lean) y [RetiroDirecto](lean/RetiroDirecto.lean)
dan el test correspondiente para el resto de la respuesta o para
todas las respuestas distintas de 1. No hace falta aquí la hipótesis
`Hasta` de la otra comparación de progresiones. Para muestras más
cortas está la [cuenta a potencia cuatro quintos](CUATRO_QUINTOS.md).

## Dos controles por recorrido

* Se reconstruyen las dos tablas especializadas con
  [cabeceras.cpp](control/cabeceras.cpp) y [restos.py](control/restos.py).
  Se prueban los impares 173, 177, 341, 499 y 509. Para cada uno se
  recorren los 6800 padres y seis restos adicionales. En los
  [34 030 orígenes distintos](evidencia/restos.txt) se verifican la
  fecha de T y ambos plazos de llegada a 1.
* [Mixtos](control/mixtos.py) resuelve primero la columna auxiliar
  y después ajusta los dígitos uno a uno desde la última marca.
  Comprueba los pasos efectivos, agrupando sólo divisiones por dos de
  paridad comprobada. En [49 módulos](evidencia/mixtos.csv) se ensayan
  todos los restos reducidos, \(r=M\) y \(r=2^{7M^2}-1\), y cinco
  destinos, para un total de 8795 caminos. La prueba general en Lean
  no depende de estos ejemplos.
