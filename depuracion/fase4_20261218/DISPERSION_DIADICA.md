# Perdices · El primer acierto de muchas palabras

[Dos rachas](RACHAS_CIMA.md) · [Paso a los mínimos](MEDIA_MINIMOS.md)

## F4-337 y F4-338. Enunciado finito

Sea \(M=2^n\), sea \(A\subset[0,M)\) un conjunto de \(N>0\)
enteros distintos y fíjese un entero B. Para cada \(0\le z<M\)
tomar
\[
 v(z)=\min_{a\in A} ((az+B)\bmod M).
\]
El promedio usa todos los multiplicadores, con el mismo peso.
Los dos resultados que hacen falta son
\[
 \#\{z:v(z)\ge2d\}\,N\le 3M(M/d)^2,
 \qquad d=2^l,\quad 0\le l\le n,                         \tag{1}
\]
\[
 \sum_{z<M}(v(z)+1)\le 25M^2/2^s
       \quad\text{si}\quad 4^s\le N.                      \tag{2}
\]
En particular el coste medio \((v+1)/M\) es menor que
\(50/\sqrt N\). La constante es uniforme en A, B y n.
Con cualquier paso impar C y un primer término c fijados,
el menor \(i\ge0\) con \(c+Ci\equiv az\bmod M\) para algún
\(a\in A\) obedece las mismas cotas. Sustituir A por sus
residuos multiplicados por \(C^{-1}\) y B por \(-C^{-1}c\).

### Cancelación exacta

Para \(g=d,2d,\ldots,M/2\) definir
\[
 f_g(x)=\mathbf 1_{\{x\bmod g<d\}},\quad
 P_g=2f_{2g}-f_g,\quad L_g(z,c)=\sum_{a\in A}P_g(c+az).
\]
El pulso \(P_g\) cambia de signo al sumar g. Para a y b fijos
\[
 \sum_{z<M}\sum_{c<g}P_g(c+az)P_g(c+bz)=
 \begin{cases}
 Md & a\equiv b\bmod 2g,\\
 0 & \text{en otro caso}.
 \end{cases}                                             \tag{3}
\]
En efecto se puede duplicar el intervalo de c y dividir la suma
por dos, pues el producto tiene periodo g. En la diagonal modular
los dos factores coinciden y en un periodo de longitud \(2g\)
hay \(2d\) valores de cuadrado 1. Fuera de ella escribir
\(b-a=2^i u\) con u impar. Entonces \(2^i\mid g\). Al trasladar
z en \(g/2^i\) y c en \(-ag/2^i\), el primer argumento no cambia
y el segundo gana g módulo \(2g\). Es una permutación del
rectángulo modular que invierte el signo.

Cada a comparte resto con a lo sumo \(M/(2g)\) miembros de A.
Como \(L_g^2\) tiene periodo g en c, en **cualquier** intervalo
I de d enteros se tiene
\[
  \sum_{z<M}\sum_{c\in I}L_g(z,c)^2\le NdM^2/(2g).         \tag{4}
\]
Aquí se sumaron juntos los términos cruzados antes de acotar.
No hay hipótesis de independencia sobre los aciertos.

### Subir el módulo conservando la ventana

Sea \(R_g=g\sum_a f_g(c+az)-dN\) y \(E_g=\sum_{z<M}\sum_{c\in I}R_g^2\)
donde z siempre recorre \(0,\ldots,M-1\). Se tiene \(R_d=0\) y
\(R_{2g}=R_g+gL_g\). De \(2(x+y)^2\le3x^2+6y^2\) y (4)
\[
  2E_{2g}\le3E_g+3NdM^2g,\qquad E_g\le3NdM^2g
\]
por inducción. Tomar \(I=B+M-d+[0,d)\) tras reducir B.
Si \(v(z)\ge2d\), cada c de I deja \(R_M=-dN\).
Cada uno de esos z aporta \(d^3N^2\) a \(E_M\), lo que da (1).

### De las ventanas al primer acierto

Para \(T=M/2^s\) poner \(E(T)=\sum_z(v(z)+1-T)_+\).
Vale \(E(M)=0\) y
\[
 E(T)-E(2T)\le T\,\#\{z:v(z)\ge T\}.
\]
Para \(T\ge2\) usar (1) con \(d=T/2\). Para \(T=1\)
basta \(N\le M\). Al sumar en potencias de dos,
\(NE(T)\le24M^2(2^s-1)\). Luego
\(\sum(v+1)\le MT+E(T)\le25MT\) si \(4^s\le N\).
Se toma el mayor s admisible para la estimación en raíz.

### Prueba formal y contraste

* [Traslación y pulsos](lean/CancelacionPar.lean) y
  [pares en la misma clase](lean/CuentaPar.lean) prueban (3) y (4).
* [Desviación](lean/DesviacionDiadica.lean) y
  [primera casilla](lean/MediaDiadica.lean) prueban (1) y (2).
  La segunda prueba admite toda v natural acotada por cada índice
  de llegada. El mínimo cumple esa hipótesis.
* [Registro del núcleo](evidencia/dispersion/nucleo.txt) con
  Lean 4.32.2 y Mathlib. La reducción del paso impar se da por escrito.
* [Control externo](control/dispersionCola.py) suma los cuadrados
  completos y en la ventana, y aparte cuenta las parejas por resto.
  Hay [60 comparaciones](evidencia/dispersion/pulsos.csv) de n entre
  4 y 8, con palabras y con conjuntos de múltiplos de una potencia
  de dos. En n igual a 8 y \(A=\{0,16,\ldots,240\}, B=253\)
  todos los z fallan con \(d=4\). Los empates modulares importan.
  Las [18 medias](evidencia/dispersion/medias.csv) incluyen el
  subgrupo de las potencias de tres.

Desde esta carpeta con los paquetes locales de
`../gao20260920/formal/.lake/packages` ya compilados.

```bash
bash control/comprobarRachasCima.sh pares
bash control/comprobarRachasCima.sh ventanas
```
