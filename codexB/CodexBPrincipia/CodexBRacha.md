# Codex B · El primer encuentro al segundo par, con fecha exacta

[El problema de los plazos de F4-295](../../depuracion/fase4_20261218/LIMITE_RELOJ.md)
· [El vecino de F4-220](../../depuracion/fase4_20261218/VUELTA_VECINA.md)
· [Cómo reflejar una racha, F4-297](../../depuracion/fase4_20261218/FECHA_DOBLE.md)
· [Ventana de enteros de Codex B](../CodexBNatural/CodexBNatural.md)

La idea de cortar el visitante en los últimos impares procede de
[svenullrich, n-f185cbae76](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-f185cbae76#n-f185cbae76),
líneas 24–34 de la copia de Omar. Su [n-23b83234f1](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-23b83234f1#n-23b83234f1),
líneas 21–33, añade el reloj libre. Aquí uso dos tritos fijos,
la reflexión de Astra y el control de llegadas tardías del laboratorio.
Las demostraciones de este documento no dependen de la validez de las notas.

## Resultado

\(T\) divide el par por dos y manda el impar a \((3x+1)/2\),
también tras 1. Sea \(H(x)\) el primer j con \(T^j x=T^d y\) para
algún \(0<y<x\) y cualquier \(d\ge0\), o infinito si no hay reunión.

**Para cada entero \(m\ge16\)**, raíz → uno de los cinco padres
\(x=r+589824t,\ t\ge0\) de peso 16 → una subfamilia a \(m-14\)
bits de t, la de \(m\) unos iniciales seguidos de dos ceros.
Equivale a
\[
       x+1=2^m v,\qquad v\equiv 3^m\bmod4 .
\]
En cada uno de estos cinco conjuntos, el encuentro con \(x-1\)
está garantizado en \(m+2\). La tabla acota la proporción en
que **ningún menor llega antes**, dentro de la ventana de §4
con \(b=0\). Las dos desigualdades son estrictas. Los mismos
límites sirven al pasar a densidad natural con m fijo.

Padre | \(a=x\bmod9\) | Fracción inferior | Fracción superior | Columnas a 14 tritos con todas las fechas
---:|---:|---:|---:|---:
65535 | 6 | 0,993438827262 | 0,996879785571 | 4751588
262143 | 0 | 0,978359892965 | 0,985681998869 | 4679466
327679 | 7 | 0,924469256200 | 0,940436438818 | 4421708
458751 | 3 | 0,940684643226 | 0,951995670008 | 4499266
524287 | 1 | 0,779756587175 | 0,802494828817 | 3729552

La última columna es una **cota inferior** entre los \(3^{14}=4782969\)
restos de t. Para cada padre hay una misma selección de esos restos
que sirve **a la vez para todos los m**. En cada resto seleccionado y
cada m hay al menos un entero de la subfamilia con \(H=m+2\) en
la ventana para \(b=14\). Los enteros pueden cambiar. En particular,
en la casilla binaria que da 373 impares consecutivos tras el padre hay
primeras reuniones en **cada fecha desde 391**, tras fijar
los 14 tritos de cualquiera de las columnas seleccionadas.
La selección de columnas es por existencia.

Es una prueba escrita con recuentos exactos externos y dos partes
en Lean. No se añade una retirada al porcentaje de 373 bits.
El caso \(m=389\) de dos ceros ya eligió **375 bits** de t.
[Residuos exactos de t](CodexBVentanas.csv) · [Control](CodexBControl.txt).

## 1. El encuentro prometido y las visitas que lo adelantan

Escribir \(Y=T^m x=3^m v-1\). A fecha m el vecino tiene sitio
\(3^{m-1}v-1\). Se tiene \(Y\equiv0\bmod4\) y las dos órbitas
coinciden dos pasos después. Además \(Y\ge2x\) y \(Y/2\) es
1 módulo 3, por lo que una llegada a este último desde un menor
tiene longitud positiva y debe pasar por Y. En consecuencia
\[
                     H(x)=m+2\ \iff\ H(x)>m .
\]
[Demostrado en Lean](CodexBReflejo.lean), teorema `exacta`, con
los lemas del laboratorio. Ésta es la razón de elegir los dos ceros.

Para controlar \(H>m\) usamos el [pase](../../depuracion/fase4_20261218/FIN_DE_RACHA.md)
a Y. Una palabra de longitud d con p impares lleva un visitante a Y,
cumple \(p\le m+u,\ 2^d3^m\le2^m3^p\), y en empate se exige inicio
menor que x. La precisión u es absoluta. Si \(p<m\), incluso \(d=p\)
es demasiado caro. Si \(p=m\) sólo queda la misma racha desde x.
Si \(p=m+1\), todos los pasos deben ser impares y resultaría
\(3(y+1)=2(x+1)\), excluido por las cinco columnas.

## 2. Una lista independiente de la longitud de la racha

Poner \(x=a+9z\). Cortar el camino del visitante dejando el
sufijo más corto con \(m+2\) impares. Empieza en un impar W.
Denotar \(t'\) la longitud anterior al sufijo y p su número de
impares. El sufijo tiene longitud \(q+m\). El criterio exacto queda
\[
\begin{split}
 W&=2^q z+b',\quad b'\ \text{impar},\quad
 q\ge4,\qquad 9(b'+1)\le 2^q(a+1),\\
 w_q(b')&=k+2,\quad T^q b'+M=3^k(a+1),\\
 F^m M&=1,\quad \#\{\text{pares en esos m pasos}\}=k,\\
 T^{t'} y&=W,\quad p=w_{t'}(y),\quad p+2\le u,\quad
                 2^{t'+q}<3^{p+2}.                             \tag{1}
\end{split}
\]
Aquí \(F(M)=M/2\) en par y \((3M-1)/2\) en impar. El resto \(b'\)
es propio del visitante. Los tritos del parámetro se denotan por b.

**Demostrado en Lean**. [CodexBPase.criterio](CodexBPase.lean) da
la equivalencia en las dos direcciones, sin tope en m ni en el
reloj del visitante. [CodexBReflejo.resto](CodexBReflejo.lean)
prueba la primera reducción. La cuenta de los tritos es externa.

Para ver el mecanismo, al retroceder sobre los últimos m pasos
desde el encuentro se obtiene
\(T^q W+M=3^k(x+1)\) con \(1\le M\le2^k\) y la condición sobre F.
En cada paso, el desplazamiento al extremo derecho se actualiza
por F. Si \(W<2^q z\), entonces \(T^q W<3^{k+2}z\) por
[FranjaPalabras.estricta](../../depuracion/fase4_20261218/lean/FranjaPalabras.lean).
La igualdad sería imposible. Restando \(2^q z\) se conserva
el peso y se resta \(3^{k+2}z\) al sitio. Por otro lado
\(3^{m+2}(W+1)\le 2^{q+m}(Y+1)\) da el máximo indicado para \(b'\).
El examen de \(q=2,3\) no deja ninguno. El precio restante no admite
igualdad entre una potencia de dos y una de tres de exponente positivo.

Desde 1, F se queda en 1 sin gastar pares. Basta por ello listar
las primeras llegadas a 1 con exactamente k pares. Para \(q\le26\)
hay 42421 posibilidades sumando los cinco padres, con primera
llegada en a lo sumo 24 pasos. Para \(q\le12\) bastan seis.
La [cuenta directa](CodexBReflejos.cpp) y la [inversa](CodexBReversa.py)
coinciden en cada fila. En la segunda se invierte F por número de
pares y luego T por número de impares. [Cantidades](CodexBFilas.csv).

## 3. Qué parte de los tritos permite una llegada anterior

Al fijar q y \(b'\), invertir T desde \(W\). Una palabra de \(t'\)
pasos y p impares es legal en una clase de z módulo \(3^p\),
por la pendiente \(2^q\) del destino. Los inversos positivos
llevan a enteros positivos. Basta llegar, por primera vez durante
la inversión, a \(3^p/2^{t'}>r_q=2^q/9\). Acortar hasta ese primer
cruce preserva el sufijo y no eleva el peso. Se mide z en
\(\mathbb Z_3\) con probabilidad de Haar.

* En todo primer cruce, el coste \(3^{-p}\) multiplicado por la
  ganancia al cuadrado es \(3^p/4^{t'}\). Es la masa de la palabra
  para bits con probabilidades \(1/4,3/4\). No hay palabras de
  primer cruce que se prolonguen entre sí. La suma de costes está
  acotada por \(r_q^{-2}\) para cada \(b'\). Hay como máximo
  \((a+1)2^q/18\) restos impares. En \(q>26\) el coste total es
  a lo sumo \(9(a+1)/2^{27}\).
* Para \(q\le26,\ p\le16\) se toma la **unión** de los cilindros
  de primer cruce. La desigualdad \(2^{p+q}<3^{p+2}\) obliga a
  \(q\le12\), de modo que la lista ya es exacta para todo \(m\ge16\).
  Se leen los \(3^{16}\) restos completos
  de z, equivalentes a 16 tritos de t. Una cuenta calcula el
  numerador inverso, otra guarda la mejor ganancia de cada sitio
  físico. Coinciden en todos los restos. El complemento da el techo.
* Para \(p>16\), sumar por palabra hasta \(t'=290\). En las ramas
  que llegan sin cruce a 290, la cota anterior se aplica a la
  continuación con el umbral dividido por la ganancia ya acumulada.
  Se descuenta todo este coste, aun donde haya intersecciones.
  Una verificación cuenta por el peso a cada paso. Otra fija el
  último impar. Su fecha sólo puede ser
  \(t_p=\lfloor(p+2)\log_2 3\rfloor-q\), pues el cruce no ocurrió
  en el paso anterior y \(1<\log_2 3<2\). De las
  \(\binom{t_p-1}{p-1}\) palabras con ese último impar se restan
  las prolongaciones de los cruces anteriores.

[Unión](CodexBPrecios.py) · [Doble lectura](CodexBVerTritos.cpp)
· [Segunda cota](CodexBColaReflejos.py) · [Cotas antes de la ventana](CodexBMedidas.csv).
Las dos cotas de pérdidas incluyen incluso reflejos que llegan
tras m. Así hay **un solo conjunto de z buenos** para todos los valores de m
y precisiones, de medida mayor que la columna `inferior12` dividida
por \(10^{12}\). En la dirección opuesta el descarte finito se hace
con pases que sí existen a precisión 18 a partir de \(m=16\).

## 4. Intervalos explícitos y reloj ilimitado del visitante

Sean \(h=\lfloor\log_2 m\rfloor+1\) y b la cantidad de tritos de t.
Elegir
\[
   K=20(m+h+48+2b),\quad u=12m+13h+608+26b,\qquad
   X=(K+4)2^m3^u .                                               \tag{2}
\]
El intervalo \([X,2X)\) recorre períodos completos de \(2^{m+2}3^u\).
Antes de seleccionar los b tritos hay \(X/(36\cdot2^m)\) orígenes
por padre con la palabra pedida. En una columna fija se divide por
\(3^b\). El parámetro z es uniforme en las cifras ternarias
restantes, ya que \(z=\lfloor r/9\rfloor+2^{16}t\).

El techo de §3 se aplica en enteros usando
[PrecioNatural.cerrada](../../depuracion/fase4_20261218/lean/PrecioNatural.lean)
a precisión 18 y con reloj de corte
\(k=\lfloor\log_2(2^m3^{18})\rfloor\). Hay altura hasta m.
Para el piso, (2) da \(2^K<2^m3^u\), usando
\(3^{12}>2^{19},\ 3^{13}>2^{20},\ 3^{608}>2^{960}\).
Los orígenes sin pase a precisión u cumplen las hipótesis de
[CodexBNatural.reparto](../CodexBNatural/CodexBNatural.lean).
En toda la ventana, a lo sumo
\[
        (K-m+1)\lceil2X/2^K\rceil N_K
\]
de ellos tienen \(H\le m\), con **cualquier d**. \(N_K\) cuenta
palabras de K bits con \(2^i\le2\cdot3^{w_i}\) en cada prefijo.
Se cuentan los destinos distintos en los últimos pasos antes de
que un visitante baje del piso o, si el destino sigue alto,
los propios orígenes prolongados. Esta parte no necesita límite
de altura ni de duración de la excursión.

Aquí basta mirar el último peso. Se tiene \(10000w_K\ge6309(K-1)\)
por \(3^{6309}<2^{10000}\). Dar a cada impar peso \(17/10\) y
sumar todas las palabras da
\[
 \frac{N_K}{2^K}\le(27/20)^K(10/17)^{6309(K-1)/10000}
                    <2\cdot2^{-K/20}.
\]
La última desigualdad se comprueba elevando a 10000,
\(2^{500}27^{10000}10^{6309}<20^{10000}17^{6309}\),
y usando \(2\cdot27^{20}<40^{20}\).
Por ello la pérdida relativa en una columna es menor que
\[
 216(K-m+1)3^b2^{m-K/20}
 \le216(100+40b)(3/4)^b2^{-48}<10^{-10}.
\]
Se usó \(m\ge16,\ m<2^h\), y \((100+40b)(3/4)^b\le105\).

Si L es la cota inferior de §3, las columnas donde la medida
condicional del conjunto común supera \(10^{-10}\) ocupan una
fracción mayor que \(L-10^{-10}\). Cada una aporta por lo menos un
entero para **cada m**, aplicando el mismo margen. De aquí la última
columna del cuadro. Para densidad natural con m fijo, el paso entre
la ausencia de pase a toda precisión y la primera visita se justifica
en [F4-288](../../depuracion/fase4_20261218/RELOJ_NATURAL.md).
La escala de las ventanas con b fijo es
\(\log_2 X=(1+12\log_2 3)m+O_b(\log m)\).

**Ejemplo.** A \(m=389,\ b=0\) sale
\(X=8924\cdot2^{389}3^{5393}\), de 8950 bits. En 262143, entre
las entradas de esa subfamilia que están en la ventana, más del
97,83 % tienen primera cita en 391. La ventana de
[CodexBNatural](../CodexBNatural/CodexBNatural.md) es mucho menor y
estudia otra población, todos los enteros de cada padre.

## 5. Repetición en el HP

[Certificado de compilación, axiomas y repetición de Lean](CodexBLean.txt)
· [Comprobación aritmética](CodexBVentanas.py) · [Huellas](CodexBHuellas.txt).
La traducción a densidades y los enteros de las tablas son externos.

```bash
c="$lab/codexB/CodexBPrincipia"
bash "$c/CodexBFormal.sh" "$lab" ~/trabajoB/mathlib
bash "$c/CodexBRepetir.sh" "$w/racha"
```
