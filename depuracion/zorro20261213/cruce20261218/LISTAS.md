# Una lista que crece con la lectura

[Ternas](TERNAS.md) · [Dos relojes](LIBRES.md) · [Última capa](CAPAS_ALTAS.md)

Para \(A\) finito de formas \(3^a u+b\), llamar \(\mu_d(A,k)\) a la
fracción de las \(2^k\) palabras comunes que dejan **más de** d estados
distintos. Se cuentan estados completos. Escribir
\(A_n=\{(a,b):0\le a\le n,\ 0\le b<2^n\}\).
Para \(k\ge1\) tomar

\[
 h=\lfloor\lfloor\log_2 k\rfloor/10000\rfloor,\quad
 n=2^h,\quad B=2^{2499h}.
\]

Para cualquier divisor de plazo entero \(m>0\) fijo, poner
\(k=\lfloor\lfloor\log_2 u\rfloor/m\rfloor\).
Salvo un conjunto de \(u>0\) de suma de \(1/u\) finita, se cumple
simultáneamente lo siguiente.

- Quedan a lo sumo dos estados en \(A_n\).
- Para cada par de la lista o bien los dos estados coinciden, o bien
  el desnivel es mayor que B y el valor mayor tras k pasos de T supera
  \(3^B\) veces al menor.
- La coincidencia vale en la progresión binaria entera
  \(u'\equiv u\bmod 2^k\) con los mismos exponentes finales.

La lista puede recortarse después de observar el parámetro. Los
exponentes elegidos son conservadores. Hasta \(k=2^{10000}-1\) se
tiene \(n=B=1\). La afirmación útil es el crecimiento sin cota,
con una sola excepción sumable. [Disyuncion](lean/Disyuncion.lean)
prueba también \(k^{2499/10000}/2^{2499}<B\le k^{2499/10000}\).

## Control de tres o más estados

Se usa el punto de referencia \(x\) de Banthia y la masa
\(M=\sum_{(a,b)\in A}\sqrt{b-3^a x}\), con todos los radicandos
no negativos. Al principio sirve \(x=0\). Para niveles a lo sumo
\(N\ge1\) y \(z\ge0,\ z^{1000}\le1+j\), las [ternas](TERNAS.md)
y la unión sobre los tríos dan

\[
 (1+j)z\,\mu_2(A,j)\le |A|^3 C N^4(1+M).
\]

Aplicar la unión desde la lista inicial costaría un factor exponencial.
Se deja leer un prefijo de \(256n\) pasos primero. Si los niveles
iniciales más la duración del prefijo son menores que N, se utiliza
el empaquetado de Banthia \(|A|\le M/1024+2^{21}N\).
La masa media tras un paso es a lo sumo \(0{,}967M+|A|\).
Restringida a las listas de más de \(2^{22}N\) elementos se obtiene
una contracción con factor \(0{,}98\). El cardinal nunca aumenta.

Con \(N=258n\) queda, para \(n\ge1\) y \(z>0\),

\[
 \mu_2(A_n,256n+j)\le 16^{-n}+
 \frac{K_2 n^8}{(1+j)z}.
\]

En la banda \(2^{10000h}\le k<2^{10000(h+1)}\) con \(h\ge20\),
\(z=2^{9h}\) basta para que la suma de las probabilidades de fallo
sobre la banda sea a lo sumo \(2^{10000}(1+4K_2)2^{-h}\).

[UniformeTres](lean/UniformeTres.lean), [FueraDeDos](lean/FueraDeDos.lean),
[Comprime](lean/Comprime.lean), [Abanico](lean/Abanico.lean),
[SerieAbanico](lean/SerieAbanico.lean) y [DosCrecientes](lean/DosCrecientes.lean).

## Cuánto cuesta llegar a un solo estado

Al ordenar los niveles se puede comparar cada nuevo elemento con
el anterior. La suma de las diferencias de nivel paga sólo el intervalo
recorrido. Con \(L=32+2^{40}2^{5200}\) se obtiene
\(\sqrt{k}\mu_1(A_n,k)\le Ln\). Para los \(2^n\) vecinos
\(V_n=\{(0,b):0\le b<2^n\}\), \(n\ge1\), las cotas son

\[
 \frac n{\sqrt{n^2+3j}}\le\mu_1(V_n,n+j)
 \le \frac{Ln}{\sqrt{n+j}}.
\]

Tras leer n bits aparecen todos los niveles \(0,\ldots,n\) para cada
palabra. Se aplica la cota inferior de [parejas](PAREJAS.md) a los dos
extremos elegidos según el prefijo. En fechas menores que n la fracción
es 1. [TodaLaLista](lean/TodaLaLista.lean), [CotaUna](lean/CotaUna.lean)
y [ExtremosLista](lean/ExtremosLista.lean).

## Desnivel creciente y dos relojes

Medir en una ventana de J fechas a partir de \(k_0+t\) la suma de
fracciones con alguna pareja aún distinta a desnivel \(\le B\).
El precio por ocupación de la banda es
\(P(B)=52(1+B)^2(C_0+8100)\) con el centro de [Ternas](TERNAS.md).
Bajo el mismo techo N para \(k_0\) pasos, el coste total queda acotado por

\[
 J\mu_2(A,k_0)+P(B)\bigl[101\mu_1(A,k_0)
 +0{,}98^t(M+50\cdot2^{21}N)\bigr].
\]

Elegir \(k_0=t=2^{10000h-1}\) y la banda anterior como ventana.
El factor cuadrático en B cuesta \(O(2^{4998h})\). La cota para un
estado aporta \(O(2^{-4999h})\) y también se controla el término
de masa. La suma por banda vuelve a ser \(O(2^{-h})\).
[VisitaUniforme](lean/VisitaUniforme.lean), [BandaLista](lean/BandaLista.lean),
[VentanaLista](lean/VentanaLista.lean), [MitadLista](lean/MitadLista.lean)
y [RadioCreciente](lean/RadioCreciente.lean).

Para \(m=1\), tomar \(H=\lfloor\log_2 k\rfloor+2+2n\), que da
cabida a los coeficientes, y el margen \(E(H,u)\) de [Ritmo](RITMO.md).
El teorema `Escalas.Regular.todo` de [Telescopio](lean/Telescopio.lean)
se aplica a toda propiedad invariante por T desde un umbral a lo sumo
\(\lfloor\exp(49E(H,u))\rfloor\) que distinga dos formas de la lista.
Para cada fecha \(l\ge k\) con \(l+1\) temprana en T hay equivalencia
entre tener el mismo color y pertenecer a la misma familia. También
vale la equivalencia de los [dos relojes](LIBRES.md).

En [el control para n=1](evidencia/particulas1.txt), de las 32.768
palabras de 15 bits, 31.243 dejan más de un estado del abanico y
17.586 más de dos. La muestra ilustra cuánto pueden tardar en
manifestarse las estimaciones. [Reproducción](TERNAS.md).
