# Avocetas · Acortar una palabra de máximo demasiado alto

Codex B · R1304–1313 · [Palabras firmes](CodexBAvocetasFirmes.md)
· [El máximo](CodexBAvocetasPico.md).

Contamos \(R_d\), firmas récord distintas de peso positivo hasta
altura \(d\). Para enteros \(w>0,\ d,L\ge0\) se demuestra
\[
 \left.\begin{array}{r}
    2^d\le3^w\\
    2(d+1)^4 3^L\le4^L
 \end{array}\right\}
 \quad\Longrightarrow\quad
 \binom dw\le2(d+1)w R_{d+2L}.
\]
[R1313](cruces/CodexBAvocetasElBinomialSeRecuperaConRecords.lean) lo expresa con enteros, sin redondear ni usar logaritmos.
El crecimiento del margen puede limitarse a orden \(\log d\).

## Qué se guarda

Sea \(i<2^d\) una palabra firme de peso \(w\), \(y=T^di\) con
el atajo que divide los pares por dos y lleva los impares a
\((3x+1)/2\). Los índices empiezan en cero. Si el máximo es mayor
que \(2^L3^w\), elegimos un peso \(u\) donde el nivel supere esa cota.
Cortamos después de \(j\) fechas para dejar en las \(k=d-j\) últimas
exactamente \(u\) impares. Sean
\[
 v=T^ji,\quad B=v\bmod2^k,\quad z=y\bmod3^u,\quad
 h=h_u,\quad e=k-h .
\]
Aquí \(h\) es la primera altura de la firma \((u,z)\). El índice \(B\)
da esa firma en \(k\), luego \(h\le k\). Elegimos cualquier índice
\(b<2^h\) de esa firma en \(h\) ([R1304](cruces/CodexBAvocetasElPesoElegidoAlFinal.lean)).

El nivel excesivo y la condición de firmeza dan
\[
 2^L3^w<3^u2^{j+e},\qquad 2^j\le3^{w-u},
 \qquad e>L,\qquad 3^w<3^u2^{j+e}.
\]
En la identidad \(2^nT^nx=3^{r_n(x)}x+E_n(x)\), con \(r_n(x)\)
el número de impares antes de \(n\), se cumple
\[
  2^j E_k(B)=2^j E_k(v)\le E_d(i)<w3^w .
\]
La primera igualdad se debe a las paridades comunes. La desigualdad
no estricta sale al componer las dos identidades. La estricta usa la
resistencia de una palabra firme. Por tanto
\[
       0\le\delta=\lfloor E_k(B)/3^u\rfloor<w2^e .
\]
Véanse [R1305](cruces/CodexBAvocetasLaParteDelErrorQueQueda.lean) y [R1306](cruces/CodexBAvocetasUnMaximoExcesivoAhorraAltura.lean).

Guardamos \(j,e\), una palabra de **longitud \(d-e\) y el mismo peso
\(w\)** y el entero \(\delta\). La palabra consta del prefijo de \(j\)
fechas de \(i\) y las \(h\) paridades de \(b\). De ella se recuperan
el prefijo, \(b,u,z\), después \(B=\lfloor2^kz/3^u\rfloor-\delta\)
y finalmente \(i\) juntando el prefijo y las \(k\) paridades de \(B\).
La reconstrucción exacta se verifica en [R1307](cruces/CodexBAvocetasVolverALaPalabraLarga.lean). Puede haber varios
códigos de una misma entrada. Cada código da a lo sumo una entrada.

## Cuánto cuesta

Con \(j,e\) fijos, hay a lo sumo
\(\binom{d-e}w\,w2^e\) entradas ([R1308](cruces/CodexBAvocetasLaCajaDeLasPalabrasRecortadas.lean)). Se permiten hasta \((d+1)^2\)
parejas de tamaños, incluso incompatibles ([R1309](cruces/CodexBAvocetasTodasLasPerdidasDelMaximo.lean)).
De \(3^5<2^8\) resulta \(5d\le8w\). Disminuir la longitud \(n\le d\)
en una unidad multiplica el binomial por \((n-w)/n\le3/8\)
cuando \(w\le n\). Vale la desigualdad sin divisiones también en los
ceros del binomial. Así,
\[
   2^e\binom{d-e}w\le(3/4)^e\binom dw .
\]
[R1310](cruces/CodexBAvocetasElPrecioDeQuitarUnaFecha.lean) y [R1311](cruces/CodexBAvocetasElAhorroPagaLaDistancia.lean) cuentan también el bit por fecha que consume la distancia.
Aun sumando todas las parejas de tamaños, las entradas de máximo
excesivo son a lo sumo \((d+1)^2w(3/4)^L\binom dw\). Cuando \(w\le d\)
y \(L\) cumple la hipótesis, esto es a lo sumo
\(\binom dw/(2(d+1))\) ([R1312](cruces/CodexBAvocetasLaSumaDeTodasLasCajas.lean)). El caso \(w>d\) es inmediato.

Por [R1302–1303](CodexBAvocetasFirmes.md), había al menos
\(\binom dw/(d+1)\) firmes, y las de máximo dentro de la cota
son a lo sumo \(w R_{d+2L}\). Restar las de máximo excesivo da
el resultado. No se ha supuesto que las órbitas converjan.
