# Perdices y Leonas · Un par entre dos rachas impares

[El primer entero en 389](PRIMER_GLOBAL.md) ·
[Cimas de precio](CIMAS_PRECIO.md) · [Mínimos con signo](GIRO_MINIMO.md)

**En una sucesión de fechas sin tope, el primer entero que sigue
esperando y el primero cuyas progresiones conservan esperas de
orden máximo cuestan a lo sumo \((5+o(1))2^J/J\) cada uno.**
Los dos enteros pueden diferir. La misma construcción, después de
los dieciséis bits iniciales, acota el mínimo de la criba con signo
en cada padre.

Para \(T(x)=x/2\) en par y \((3x+1)/2\) en impar incluso después
de 1, \(w_j\) cuenta las entradas impares en \(0,\ldots,j-1\).
Sea \(H(x)\) la primera fecha \(j\) en que \(T^j x=T^d y\) para
algún \(0<y<x,\ d\ge0\), infinita si no existe. Para \(J\ge16\)
se usan dos mínimos globales
\[
 m_H(J)=\min\{x>1:H(x)>J\},\quad
 m_{\rm todos}(J)=\min\{x>1:\forall b\ge0,\
      D_{x+2^J3^b\mathbb N}(i)\asymp_{x,J,b}F(i)\}.
\]
Aquí D es la densidad relativa de \(H>i\) en los parámetros de
cada progresión, \(F(i)=2^{-(1-\beta)i}/(1+i)^{3/2}\),
\(\beta=H_2(\log_3 2)\) en bits. El segundo mínimo se refiere al
orden de la cola cuando \(i\) crece. Los dos existen y valen a lo
sumo \(2^J-1\) por [F4-314 y F4-315](CIMAS_PRECIO.md) y el
argumento de altura siguiente con \(x=2^J-1,\ U=3^J-1\).

## F4-333 y F4-334. Dos elecciones a una altura

Sea \(G_j=3^{w_j}/2^j,\ A_j=(T^j x+1)/G_j\). Cada paso impar
mantiene A. Cada paso par desde i lo aumenta en \(1/G_i\).
Supongamos \(x>1,\ U>2,\ T^d x\ge U\) y
\[
  U+1>(3/2)^{J-1}(x+1),\qquad A_d(x)<x+2.                    \tag{1}
\]

1. Elegir el menor origen positivo y que alcanza o supera U.
   Está entre 2 y x. Una llegada ocurre en fecha \(j\ge J\),
   pues \(T^j y+1\le(3/2)^j(y+1)\). Una visita a fecha J desde
   un origen menor se prolongaría hasta j. Así \(H(y)>J\).
   Esta parte sólo usa la primera desigualdad.
2. Minimizar primero el coste de llegada y luego el origen,
   como en [F4-313](CIMAS_PRECIO.md). El ganador \((y,j)\)
   tiene \(y+1\le A_j(y)<x+2\), luego \(1<y\le x\) y \(j\ge J\).
   Además \(U\ge x+1\) da \(G_j(y)>1\). Por la minimalidad no hay
   pase a ninguna de las bandas a ninguna precisión. El paso de
   las bandas al orden de la cola es la prueba escrita de F4-314,
   con \(J\le j\). Por tanto \(m_{\rm todos}(J)\le x\).

Para conseguir (1) pedir, con \(k,m\ge1\),
\[
  x+1=2^k a,\qquad 3^k a+1=2^{m+1}q .
\]
Hay k impares, un par y al menos m impares. En \(d=k+1+m\)
se tiene \(T^d x+1=3^m q\) y \(A_d=x+1+(2/3)^k\). Tomando
\(J=k+m-1\) y \(U=T^d x\) se obtiene (1) porque
\(G_d=(3/2)^{J-1}\,9/8\). En particular, para
\(M(J)=\max(m_H(J),m_{\rm todos}(J))\) se tiene \(M(J)\le x\).
**No hace falta que el candidato x sea uno de los ganadores.**

### Una sucesión infinita

Tomar \(a=5,\ m=n+2,\ n\ge0\). Existe \(0<k<2^{n+1}\) con
\(5\cdot3^k\equiv-1\bmod 2^{n+3}\). Para \(n=0\) sirve \(k=1\).
La identidad
\[
   3^{2^{n+1}}=1+2^{n+3}(2t+1)
\]
se mantiene al cuadrar, con un nuevo t. Al pasar al bit
siguiente se elige k o \(k+2^{n+1}\), pues exactamente una de
las dos opciones lo acierta. En \(J=k+n+1\) resulta
\[
 M(J)<5\cdot2^k,\qquad \frac{J M(J)}{2^J}
          <5(1+n/2^{n+1}).
\]
Así \(\liminf J M(J)/2^J\le5\). Si todos los \(H(x)\) para
\(x>1\) son finitos, los ganadores físicos tienden a infinito y
\[
 \limsup_{x\to\infty}\frac{H(x)-\log_2 x}{\log_2\log_2 x}\ge1 .
\]
En efecto la diferencia es al menos \(n+1-\log_2 5\) y el
denominador es a lo sumo \(n+1+o(1)\).

El mismo levantamiento desde los restos 1 y 3 módulo 8 recorre
exactamente una vez esos dos conjuntos módulo \(2^s\) en
\(2^{s-2}\) potencias sucesivas de 3 para \(s\ge3\).
Cada paso cubre los dos levantamientos y hay tantos exponentes
como residuos. La vuelta y la cobertura se comprueban en
[OrdenTres](lean/OrdenTres.lean).

[Control externo](evidencia/rachasCima/cimas.csv).
En 389, \(k=167,\ m=223\) dan una cota de 383 bits. En 672,
\(k=107,\ m=566\) dan 663 bits. El primer entero físico en 389
es mucho menor, 1200991791. El interés de la construcción es
que se extiende sin tope. La [columna con 5](evidencia/rachasCima/columna.csv)
se controla hasta \(n=80\) con residuos, sin escribir los orígenes enormes.

## F4-335 y F4-336. Aplicación en los 6800 padres

En \(x=r+589824t\) escribir \(Z=T^{16}r,\ W=w_{16}(r)\),
\(C=3^{W+2}\). Entonces \(T^{16}x=Z+Ct,\ w_{16}(x)=W\).
Se usa la criba con signo de [F4-224](GIRO_MINIMO.md).
El umbral es \(c_j=\lfloor4961j/7863\rfloor+1\). Se exige peso
al menos \(c_j\) y en igualdad se pide un impar en el primer
sitio de resto 1 módulo 3 desde j, si ya se lee en la palabra.
\(m_r(K)\) es el menor parámetro vivo en \(16+K\).
Poner
\[
 \ell=c_{16+K}+1-W,\qquad 3\le\ell,\quad\ell+1\le K .
\]
Para todo \(k\ge2,\ m\ge1,\ k+m=\ell\), hay una única clase
módulo \(2^{\ell+1}\) que satisface
\[
 Z+1+Ct=2^k a,\qquad 3^k a+1=2^{m+1}q .                 \tag{2}
\]
Primero se despeja a módulo \(2^{m+1}\) y luego t, siempre
con coeficiente impar. En su representante no negativo mínimo
la palabra comienza por \(1^k0\,1^m\). En el par se llega en
resto 2 con peso que permite el paso porque \(W\ge11,\ k\ge2\).
El impar siguiente en resto 1 consume la exigencia pendiente.
Al terminar, \(W+\ell=c_{16+K}+1\) deja libre toda la cola.
En consecuencia
\[
                 m_r(K)<2^{\ell+1}.
\]
Para \(K=373\), \(\ell\) va de 231 a 236. Elegir el menor t
de (2) entre todas las posiciones da entre 4 y 23 bits de
ahorro frente al exponente \(\ell\), medido por
\(\ell-\mathrm{bitlength}(t)\). Se comprobaron los 6800
padres contra los [mínimos exactos](evidencia/minimos373.csv),
la trayectoria y el despeje inverso
\(2^{\ell+1}q=3^k(Z+1+Ct)+2^k\).
[Distribución](evidencia/rachasCima/pesos.csv) ·
[Seis casos](evidencia/rachasCima/pilotos.csv).

## Alcance y control

Lean verifica [los dos criterios y las rachas](lean/DosRachasCima.lean),
[la sucesión](lean/ElevarRacha.lean), [la supervivencia](lean/DosRachasSigno.lean)
y [la existencia por padre](lean/ClaseRachas.lean).
El segundo criterio llega en Lean hasta el ganador sin pases.
La inferencia de densidad, los límites y la unicidad modular se
dan por escrito. Los recuentos usan [dos parámetros independientes](control/posicionPar.py).
[Registro del núcleo](evidencia/rachasCima/nucleo.txt).

```bash
bash control/comprobarRachasCima.sh datos
bash control/comprobarRachasCima.sh cimas
```
