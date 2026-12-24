# Avocetas · Las siete firmas sin dos copias vecinas

Codex B · 23 de diciembre de 2026 · R1001–1020 · [Índice](CodexBAvocetasIndice.md).

## Qué se repite

En el [tablero de R653](CodexBAvocetasParidad.md) tomamos \(a=0,m=1\).
A altura \(d\) la columna \(i\), \(1\le i<2^d\), reúne las entradas
\(i+2^d p\), con \(p=0,1,2,3\). Usamos \(T(x)=x/2\) para el par y
\(T(x)=(3x+1)/2\) para el impar. La fecha 0 es la entrada y seguimos
iterando en \(1,2,1\). Para los cálculos auxiliares se admite \(T(0)=0\).

La **firma** de \(i\) es \((w,y)\). Aquí \(w\) cuenta los impares en
las fechas \(0,\ldots,d-1\) e \(y=T^d i\). Para todo prefijo \(p\ge0\)
se tiene

\[
                T^d(i+2^d p)=y+3^w p .
\]

Buscamos dos columnas consecutivas del piso siguiente que reproduzcan
esta misma fila de llegadas en fecha \(d+1\). En este problema de copia
se exige igualdad exacta en esas fechas. El encuentro de R653 admite
relojes diferentes y puede lograrse en otras fechas.

**Teorema.** Desde \(d=7\) hay exactamente siete firmas positivas sin
copia en dos columnas consecutivas. Escribiendo \(U_w=3^w-1\) y
\(V_w=(3^w-1)/2\), son

| Peso | Llegada | Número de índices de esa firma |
|---|---|---|
| \(1\) | \(1\) si \(d\) es par, \(2\) si es impar | \(\lceil d/2\rceil\) |
| \(w=d-2k,\quad k=0,1,2\) | \(U_w\) | \(k+1\) |
| \(w=d-2k-1,\quad k=0,1,2\) | \(V_w\) | \(k+1\) |

En total hay **\(12+\lceil d/2\rceil\) índices**. Los doce de peso
alto se obtienen restando \(1,3,4,11,12,16\) tanto a \(2^{d-1}\)
como a \(2^d\). En el mapa de altura 30 quedan 27 de 1 073 741 823.
Estas excepciones son de copia. [El paso al amarre](CodexBAvocetasMargen.md)
explica cómo eliminarlas al comparar alturas.

## Por qué bastan los comienzos de la forma \(1^a01\)

Los bits indican paridades en orden cronológico. El comienzo es
**favorable** si tras \(a\ge0\) impares aparecen un par y un impar,
con \(a+2\le d\). Esto equivale a \(T^a i\equiv2\bmod4\) y \(a\)
impares previos. Para \(x=i+2^d p\) se conserva ese comienzo y
\(T^a(2x+1)=2T^a x+1\). Poniendo \(T^a x=2u\), con \(u\) impar,
se obtiene

\[
 T^3(4u+1)=T^3(4u)=T^2(2u)=(3u+1)/2.
\]

Así \(2i\) y \(2i+1\) son copias. Basta que algún representante
de la misma firma tenga el comienzo favorable. [R1019](cruces/CodexBAvocetasLasDosColumnasGemelas.lean) prueba las
igualdades para todo prefijo. La necesidad, incluso para una pareja
sin alineación prescrita, se demuestra al final.

## Clasificación de firmas

El representante auxiliar \(0\le i<2^d\) cumple \(0\le y<3^w\).
Si \(w>0\), \(3\nmid y\). Al añadir una fecha se elige \(i\)
o \(i+2^d\) para obtener la paridad \(b\) pedida en esa fecha.
Las opciones dan \(y\) o \(y+3^w\), de paridades distintas. La
nueva firma es \((w+b,z)\), determinada por

\[
          2z\equiv 3^b y+b\pmod {3^{w+b}},\qquad 0\le z<3^{w+b}.
\]

Por tanto se puede sustituir un comienzo por otro de la misma longitud
y firma, y añadir las mismas paridades al final. Anteponer ceros conserva
peso y llegada. [R1001](cruces/CodexBAvocetasLaFirmaDelSufijo.lean) y [R1002](cruces/CodexBAvocetasElPrimerParAntesDeUnImpar.lean) formalizan los dos pasos y el comienzo.

Para un índice positivo, sólo pueden quedar sin comienzo favorable
las firmas de \(0^{2k}1^w\) y \(0^{2k}1^w0\), con \(w\ge1\) y
\(k<3\) o \(w=1\). Sus llegadas son \(U_w,V_w\), respectivamente.
La inducción de [R1003](cruces/CodexBAvocetasLosDosExtremosDeUnaFirma.lean), [R1004](cruces/CodexBAvocetasLosComienzosQueSeReordenan.lean) y [R1005](cruces/CodexBAvocetasElCatalogoDeLasSieteFirmas.lean) añade una paridad por vez.

- Una cantidad impar de ceros iniciales antes de un 1 permite empezar
  por 01. Con peso uno, dos ceros al final conservan la llegada.
- Si \(w\ge2\), el prefijo \(1^w00\) tiene la firma de
  \(0\,1^{w-1}01\). Es la misma congruencia \(4z\equiv-1\bmod 3^w\).
  Para \(w=1\) se usa \(100\longleftrightarrow001\).
- Para \(k>0\), \(0^{2k}1^w01\) admite el reemplazo
  \(0^{2k-1}1^{w+1}00\). Con \(k=0\) ya empieza como se desea.
- Desde seis ceros iniciales, \(00000011\) puede cambiarse por
  \(01010000\). Ambos tienen firma \((2,8)\).

Para probar que la lista es exacta, una llegada \(V_w\) obliga a
terminar en par y recuperar \(U_w\). En \(U_w\), para \(w\ge2\), un
último par obligaría a retroceder por los restos
\(-2,-4,-8,-16\bmod9\). Los tres primeros fuerzan otro par.
En particular, llegar a \(5\bmod9\) por impar exigiría un múltiplo
de tres como predecesor cuando ya hubo un impar. Si sólo se permiten
cuatro pares, el comienzo restante tendría todos sus pasos impares,
con llegada \(-1\bmod9\), incompatible con \(-16\). Por tanto se quita
un impar final y se repite con un peso menos. El peso uno se resuelve
por alternancia. [R1006](cruces/CodexBAvocetasQueParidadPermiteLaLlegada.lean), [R1007](cruces/CodexBAvocetasCuatroParesNoAlcanzan.lean) y [R1008](cruces/CodexBAvocetasLasSieteFirmas.lean) prueban la exclusión y la
existencia de cada firma, incluidos los pisos iniciales.

## Índices exactos

Para \(w=1\) se toma \(k=\lfloor(d-1)/2\rfloor\). Los representantes
son los enteros \(i\) determinados por
\(3i+4^r=4^{k+1}\), con \(0\le r\le k\).
Para los otros seis grupos se escribe \(d=w+2k+b\),
\(b=0\) en \(U_w\) y \(b=1\) en \(V_w\). Se obtiene

\[
         i=2^{d-b}-\frac{2\cdot4^k+4^r}{3},
         \qquad 0\le r\le k.
\]

[R1009](cruces/CodexBAvocetasElBitQueSeAnade.lean) y [R1010](cruces/CodexBAvocetasLasDosOperacionesDelBorde.lean) reconstruyen el bit alto. [R1011](cruces/CodexBAvocetasUnImparCadaDosPisos.lean) da la recurrencia
de peso uno. [R1012](cruces/CodexBAvocetasLasDocePosiciones.lean) y [R1013](cruces/CodexBAvocetasTodasLasPosiciones.lean) deducen todas las posiciones y [R1014](cruces/CodexBAvocetasCuantasPosicionesTieneCadaParte.lean)
y [R1015](cruces/CodexBAvocetasDoceMasLaMitad.lean) comprueban que las tres partes están dentro del tablero,
son disjuntas y tienen el cardinal anunciado.

## Por qué tampoco sirve otra pareja

Toda pareja consecutiva en el piso siguiente tiene un miembro par
\(2i\). Si ambos reproducen las llegadas en \(p=0,1\), la pendiente
\(3^w\) les fija también el peso. El par aporta un representante
de la firma original. En el caso \(V_w\) se quita el último par de
cada trayectoria.

Para \(U_w\) con \(k<3\), la vecina impar debería tener \(2k+1\)
pasos pares. [R1016](cruces/CodexBAvocetasLaQuintaDivision.lean) refuerza la exclusión anterior a cinco pares si
\(w\ge3\), esta vez módulo 27. Con cuatro pares finales, quedaría
el resto \(11\bmod27\) y a lo sumo un par. Si acaba por impar, el
predecesor vale \(7\bmod9\) y necesita un par más. Si acaba por par,
el predecesor es \(-32\bmod27\). En ambos casos se contradice la
llegada del tramo de puros impares.

[R1017](cruces/CodexBAvocetasUnSoloVecinoImpar.lean) reduce así al peso dos, con comprobación en el núcleo hasta
127, o al peso uno por congruencia módulo tres. El único candidato
impar requiere \(k=2\) y distancia 15 al extremo. Los pares posibles
están a distancias 22, 24 o 32. [R1018](cruces/CodexBAvocetasUnBordeNoTieneVecina.lean) excluye ambos órdenes.
[R1020](cruces/CodexBAvocetasLaParejaDeLaMismaFirma.lean) concluye que tener alguna pareja que copie los prefijos 0 y 1
equivale a tener una pareja alineada \(2t,2t+1\) que copie todos
los prefijos, y a tener un representante favorable.

## Contraste independiente

[El programa](control/CodexBAvocetasFirmas.py) toma las paridades
directamente de \(T\). Hasta \(d=16\) vuelve a calcular incluso el lado
par en la comprobación literal. Hasta \(d=24\) agrupa todas las firmas
con NumPy. En \(d=24\) encuentra 16 777 215 índices, 3 213 594 firmas,
9 465 152 índices que copian con su vecina de la derecha y 11 648 414
con al menos una de las dos vecinas. Tras admitir representantes quedan
24 índices sin copia. Los [conteos](evidencia/CodexBAvocetasFirmas.txt)
se reproducen desde la carpeta de fase con

```sh
python3 -I -B control/CodexBAvocetasFirmas.py --hasta 24 --literal 16 --bordes 25 31 32 63 64 127 128 255 256 511 512 1023 1024
```

En las alturas de `--bordes` se revisan sólo los índices predichos y
sus vecinas. La afirmación universal procede de las pruebas anteriores.
