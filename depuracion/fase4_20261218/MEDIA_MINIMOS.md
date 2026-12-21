# Perdices y Leonas · Ahorro medio en intervalos de fechas

[Dos elecciones de una cima y criba por padre](RACHAS_CIMA.md) ·
[Dispersión de residuos](DISPERSION_DIADICA.md) ·
[Alcance de la barrera](LIMITE_RELOJ.md)

**El coste relativo de los mínimos se hace pequeño en promedio
en todo intervalo largo, independientemente de dónde se tome.**
Se promedian fechas enteras consecutivas con igual peso.
La afirmación de los padres admite el máximo entre los 6800
dentro de la suma.

Se mantiene \(T(x)=x/2\) en par y \((3x+1)/2\) en impar, incluso
tras 1. \(H(x)\) es la primera fecha j con \(T^jx=T^dy\)
para algún \(0<y<x,\ d\ge0\), con espera infinita en su ausencia.
\(w_j\) cuenta los impares de las primeras j entradas. Usamos
los [dos mínimos de F4-334](RACHAS_CIMA.md), el primer entero
mayor que 1 con \(H>J\) y el primero cuyas progresiones de paso
\(2^J3^b\) para todo b tienen cola de espera de orden máximo
en densidad natural relativa. Llamar \(M_*(J)\) al mayor de ambos.
En el padre \(r+589824t,\ t\ge0\), \(m_r(K)\) es el primer
parámetro que sobrevive a la criba con signo en \(16+K\).
Sea \(\ell_r(K)=\lfloor4961(16+K)/7863\rfloor+2-w_{16}(r)\).

## F4-339 y F4-340. La construcción

Fijar \(n\ge3,\ 1\le h<n,\ M=2^n\). Leer par como 0 e impar
como 1. Sea A el conjunto de \(V+1\) para \(0\le V<M\) cuya
palabra de longitud n empieza por 01 y tiene h ceros.
Sus elementos están entre 1 y \(M-1\) y son impares.
\[
                  N=|A|=\binom{n-2}{h-1}.
\]
En efecto, al pasar de i a \(i+1\) bits los dos levantamientos
difieren tras i pasos en \(3^{w_i}\), impar. Conservan la
palabra anterior y reparten exactamente los dos bits siguientes.

Para anteponer k impares elegir \(x+1=2^k a\). Se tiene
\(T^k x+1=3^k a\). Es suficiente que
\(a\bmod M\in zA\), con \(z=3^{-k}\bmod M\), para leer una
de las palabras de A a continuación. Se usará el primer acierto
de una progresión. El [lema de F4-338](DISPERSION_DIADICA.md)
acota la media del índice más uno, dividido por M, por
\(50/\sqrt N\) si z recorre todos los residuos. En una vuelta
completa de k, z recorre exactamente los restos 1 y 3 módulo 8
[por F4-334](RACHAS_CIMA.md). El coste es no negativo, por lo
que restringirse a esos restos cuesta un factor a lo sumo 4.
Para k de una paridad fijada el factor es 8.

**Criterio global.** Si \(V=T^k x\) y hay h pares en los n pasos
siguientes, se tiene
\[
       2^n(T^n V+1)\le3^{n-h}(V+2^h).
\]
Inducir desde el primer paso. En un par se duplica el margen
de la cola al despejar el primer factor dos. En un impar basta
\(1+2\cdot2^h\le3\cdot2^h\). Así, para \(k\ge2h>0\),
\[
 A_{k+n}(x)=\frac{2^{k+n}(T^{k+n}x+1)}{3^{k+n-h}}
    \le x+1+(2/3)^k(2^h-1)<x+2 .
\]
En particular basta contar pares sin localizar sus posiciones.
Para \(s=J-1,\ n=192t,\ h=4t,\ k=s+11t-n\), \(t\ge1\),
la ganancia de altura es
\[
   \frac{3^{k+n-h}}{2^{k+n}}=(3/2)^s(2187/2048)^t>(3/2)^s .
\]
También \(T^{k+n}x+1\) es al menos esa ganancia por \(x+1\).
Elegir el menor a en \(zA\bmod M\). Es positivo. Se satisfacen
las dos condiciones de F4-334 si \(k\ge8t\). Por tanto
\[
      M_*(J)/2^J < 2^{11t-1}a/M .                       \tag{1}
\]

**Criterio con signo.** Ahora tomar \(n=5h,\ W=w_{16}(r)\),
\(Z=T^{16}r,\ C=3^{W+2},\ \ell=\ell_r(K),\ k=\ell+h-n\).
Se usa la racha desde \(Z+Ct\). Suponer
\(k\ge4n,\ 2^k\ge Z+1,\ k+n\le K\). Elegir \(1\le c\le C\)
con \(2^kc\equiv Z+1\bmod C\). Buscar el menor \(i\ge0\) con
\(a=c+Ci\) en \(zA\bmod M\) y poner
\[
  t=(2^k a-Z-1)/C,\qquad 0\le t<2^k(i+1).
\]
El t entero así obtenido se usa en el padre. Tras la racha el
peso \(W+k\) excede en al menos uno el umbral hasta \(16+k+n\).
Esto se sigue de \(W\ge11,\ k\ge4n,\ n\ge5\).
El primer par desde resto 2 y el impar siguiente desde resto 1
despejan el signo pendiente. En los demás pasos de la palabra
ya sobra peso. Al acabar, \(W+k+n-h=W+\ell\) deja libre toda
la cola hasta el corte. Resulta
\[
             m_r(K)/2^\ell < 2^h(i+1)/M.               \tag{2}
\]
Las tres condiciones de entrada valen por ejemplo para
\(K\ge20n+100\). Para la segunda usar
\(Z+1\le(3/2)^{16}(r+1)\le3^{18}\).

## F4-341. Dos cotas uniformes en el comienzo del intervalo

Para todo \(X\ge1\) entero,
\[
 \sup_{J_0\ge16}\ \frac1X\sum_{J=J_0}^{J_0+X-1}
               \frac{M_*(J)}{2^J} \ll X^{-1/64},        \tag{3}
\]
\[
 \sup_{K_0\ge0}\ \frac1X\sum_{K=K_0}^{K_0+X-1}
            \max_r\frac{m_r(K)}{2^{\ell_r(K)}}\ll X^{-4/25}.       \tag{4}
\]

**Prueba de (3).** Para X grande tomar el mayor múltiplo n de
192 con \(2^n\le X\). Las fechas \(J<2n\) cuestan en total
\(O(n)\) por el techo \(2^J-1\). En el resto, k recorre un
intervalo de longitud a lo sumo X y satisface \(k\ge8t\).
Se usan vueltas completas de \(2^{n-2}\) y a lo sumo una
adicional para cubrir la fracción final. Por (1) y F4-338
la media queda acotada por
\[
                 O(n/X+2^{11t}/\sqrt N).
\]

**Prueba de (4).** Tomar el mayor múltiplo n de 5 con
\(2^n\le X/2^{30}\). Para cada padre las fechas
\(K<20n+100\) cuestan \(O(n)\) por F4-336, aplicable ya en
\(K\ge16\). Las anteriores forman un conjunto fijo y finito.
En el resto cada k aparece a lo sumo dos veces porque
\(1/2<4961/7863<1\). Los k están en un intervalo de longitud
a lo sumo X.

Hay que fijar c **antes** de usar el promedio. Es suficiente
fijar k módulo \(2\cdot3^{W+1}=\varphi(C)\), por Euler.
En un periodo común de longitud \(P=3^{W+1}2^{n-2}\) cada una
de estas clases recorre todos los exponentes de su paridad
módulo \(2^{n-2}\), una vez cada uno. En efecto el paso dividido
por dos es impar. Luego z recorre toda una de las dos clases
módulo 8. Se aplica F4-338 con el paso C y el c ya fijado.
Al reunir las clases la misma cota media vale con el factor 8.
Se tiene \(P\le X\) porque \(W\le16\). Al igual que antes,
se puede completar la última vuelta. La media por padre
es \(O(n/X+2^h/\sqrt N)\) por (2). La suma de las 6800 cotas
mayora la media de los máximos.

**Exponentes.** Con \(p=h/n\) fijo se tiene
\[
 N=\frac{h(n-h)}{n(n-1)}\binom nh
      \ge p(1-p)\,\frac{2^{nH_2(p)}}{n+1}.
\]
Usar que h es una moda de la binomial de parámetros n y p,
luego su probabilidad es al menos \(1/(n+1)\).
En (3), \(p=1/48\) y
\(H_2(p)/2-11/192>1/64\) por \(48^{48}>128\cdot47^{47}\).
En (4), \(p=1/5\) y \(H_2(p)/2-1/5>4/25\) por
\(5^{25}>2^{58}\). La holgura estricta absorbe \(\sqrt{n+1}\).
En ambos casos \(n=\log_2 X+O(1)\). Para X acotado se aumentan
las constantes usando los mismos techos iniciales. Esto prueba
(3) y (4).

En particular, para cada \(\delta<4/25\), en cualquier intervalo
de longitud X salvo \(O(X^{1-4/25+\delta})\) fechas, **todos**
los padres cumplen \(m_r(K)\le2^{\ell_r(K)}X^{-\delta}\).
La versión global usa \(1/64\). Las constantes pueden ser grandes.
Son cotas superiores asintóticas. Queda sin decidir si los
mínimos crecen sin límite y si cada entero obtiene un visitante.
No se descuentan casillas por este argumento.

## Verificación y alcance

[Lean para el margen y los dos orígenes](lean/ColaDeCima.lean) ·
[Cola con signo](lean/ColaConSigno.lean) ·
[Desde el residuo](lean/ResiduoDeCola.lean) ·
[Registro 4.35.0-rc2](evidencia/dispersion/colas.txt).

El [lema de dispersión](DISPERSION_DIADICA.md) se verifica aparte
con Mathlib en 4.32.2. La relación entre ambos, los promedios
sobre progresiones de exponentes, el cálculo binomial y las
consecuencias de densidad tienen prueba escrita.

[Control externo](control/dispersionCola.py). Si los pares ocupan
\(b_0<\cdots<b_{h-1}\), entonces
\(V+1\equiv-\sum_{i=0}^{h-1}2^{b_i}3^{i-b_i}\pmod{2^n}\)
para el representante de la palabra. Se obtiene sumando los
incrementos del coste y usando que el numerador final contiene
\(2^n\). Se cotejó con las trayectorias directas en los cortes
pequeños. En (1) con \(n=192\) se usaron las 1125180 palabras,
comprobando los ganadores por T. En \(J=389\) se obtuvo
\(k=207\) con pares en \(0,29,74,93\) de la cola y cota de
380 bits. En (2) se compararon el mínimo de la progresión y el
despeje directo de t en treinta casos. El ahorro frente al
exponente \(\ell\) varió entre −1 y 14 bits.
[Alturas](evidencia/dispersion/alturas.csv) ·
[Parámetros](evidencia/dispersion/testigos.csv).

```bash
bash control/comprobarRachasCima.sh ventanas
bash control/comprobarRachasCima.sh colas
```
