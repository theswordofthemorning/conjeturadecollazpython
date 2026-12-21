# Una progresión dentro de cada clase pendiente

[Criba de partida](PRECISION.md) · [Teorema en Lean](lean/TrasCorte.lean) · [Aporte por casa](MARGEN.md)

## Qué le ocurre a la pareja

En el salón de Omar se fija el baile que ya se vio hasta la hora de
cierre. Incluso si el último signo está elegido y hay cifras ternarias
fijadas, se pueden escoger nuevas parejas con la misma historia y
darles una cita alta. Sigue abierta la posibilidad de que la pareja
concreta que se sigue eluda todas esas citas.

En positivos, \(T(x)=x/2\) en los pares y \((3x+1)/2\) en los
impares. Se continúa después de 1. Sean \(n>1,\ h\ge1\),
\(y=T^h n,\ w=w_h(n)\) el número de impares de los primeros
\(h\) pasos y \(\lambda=3^w/2^h\).
Fijar \(u\) impar múltiplo de tres y considerar
\[
 N=n+2^h u t,\quad Y=T^h N=y+3^w u t,\quad t\ge0.
\]
El signo \(s\) se decide por la paridad en el primer sitio con
resto 1 módulo tres, comenzando en \(Y\) y avanzando mientras el
resto sea 2. Es la convención de [Códigos](../zorro20261213/cruce20261218/CODIGOS.md).
Conservamos el signo exigido al corte. Escribir \(z=(y\bmod3)-1\)
cuando el resto es 1 o 2.

### Resultado

Para \(s,z\in\{0,1\},\ \lambda>1,\ 3^s\lambda\ge3\), hay una misma
escala \(e\) tal que **para todo** \(p\ge4\) existe una progresión
de \(t\) de paso \(2^{e+p+2}\) con las siguientes propiedades.

* \(Y\) tiene el signo \(s\) y \(x=T^eY\) cumple \(N\le x<2N\).
* \(m=\lfloor x/2\rfloor\) es positivo y menor que \(N\).
* \(T^{h+e+p+2}N=T^{p+1}m\), con sitios distintos un paso antes.
* Desde la fecha \(h\) hasta la reunión, ambos extremos incluidos,
  la trayectoria de \(N\) se mantiene a altura al menos \(N\).

[`desdeOrigen`](lean/TrasCorte.lean) prueba estas afirmaciones en Lean
y la existencia del socio. La distinción previa a la cita concierne
a ese desfase de relojes. Quedan libres las reuniones con otros
visitantes. Si el prefijo ya era alto, la altura se mantiene desde 0.

Los supervivientes de la prueba lateral en el corte cumplen las
hipótesis de pendiente. Basta considerar el visitante vacío al
centro y, para \(s=0\), el de izquierda. La igualdad de potencias de
dos y de tres se excluye para \(h>0\). Cada condición ternaria del
origen puede conservarse incorporándola en \(u\).

## Cómo se impone la cita

La [preparación](lean/Preparar.lean) comienza con el bit físico \(s\)
si \(z=0\) y con \(110s\) si \(z=1\). En el segundo caso los tres
primeros restos son 2 y el siguiente es 1. En ambos casos se decide
el signo exigido. Añadir \(d\) divisiones por dos. Tomar
\[
 A=3^s9^z,\quad C=3^s5z+8^z s,\quad
 e=1+3z+d,\quad 2^e<A\lambda<2^{e+1}.
\]
Tal \(d\ge0\) existe por la hipótesis de pendiente. La ecuación
\(2^e x=AY+C\) fuerza las paridades de la preparación. Por comparación
de pendientes, \(N\le x<2N\) a partir de cierto \(t\).
La [selección](lean/Escala.lean) impone además
\[
 x+1=2^p q,\qquad 3^p q\equiv1\bmod4 .
\]
En efecto, \(q\equiv3^p\bmod4\), por lo que
\(AY+C+2^e\equiv2^{e+p}3^p\bmod 2^{e+p+2}\).
La pendiente \(A3^w u\) en \(t\) es impar. Hay una única clase para
cada \(p\). Se puede avanzar en ella tanto como se necesite.

Desde \(x\) se leen \(p\) impares y dos pares. Desde \(m\) se leen
\(p-1\) impares, un par y un impar. Ambos llegan a
\((3^pq-1)/4\). Como \(3^p\ge4\cdot2^p\) para \(p\ge4\), la pareja
se reúne sin descenso del origen. [Mitad](lean/Mitad.lean) prueba la
igualdad incluso para \(p\ge1\) y la garantía de altura para \(p\ge4\).
En el [ensayo](evidencia/40.txt) a \(h=30,\ p=3\) bajaron antes 385
de los 6800 ejemplos y con \(p=4\) ninguno.

## Densidad de la construcción

La siguiente deducción es escrita. Las clases son disjuntas por
\(v_2(x+1)=p\). La unión para \(p\ge P\) está encerrada en una sola
terminación de \(e+P\) bits. Las excepciones iniciales por altura
se pueden tomar uniformes en \(p\) por la comparación de pendientes.
La densidad de cada signo en \(t\) es \(1/2\) por
[Equilibrio](../zorro20261213/cruce20261218/lean/Equilibrio.lean).
Por tanto la fracción ganada dentro de la clase con signo es
\[
 2\sum_{p\ge4}2^{-e-p-2}=2^{-e-4}>\frac1{16 A\lambda}
 \ge\frac1{432\lambda}.
\]
Así se obtiene una garantía en toda clase que cumpla las hipótesis.
Su valor se hace pequeño si la pendiente crece. Esta cuenta no da
independencia entre consultas sucesivas. No se pueden multiplicar
descuentos solapados.

## Qué procede de la fase 3

Para \(p=4\) se tiene \(x\equiv15\bmod64\). La identidad de la
mitad y la elección de una escala por mitades ya estaban en
[Prefijo en pie](../zorro20261213/PREFIJO_EN_PIE.md). También hay un
[criterio físico de un paso](../zorro20261213/FECHA_DE_UN_PASO.md)
para el origen que se esté siguiendo. Y antes del cruce ya se
conocían [progresiones altas en las 6800 casas](../zorro20261213/NIVELES_EN_PIE.md).

El aporte aquí es imponer el signo heredado en el mismo parámetro
con sus restricciones ternarias, admitir toda longitud \(p\ge4\)
y cuantificar la ganancia que persiste tras los descuentos de F4-37.
El problema que deja F4-44 es el coste de elegir específicamente
\(d\) mitades consecutivas. Si sólo queremos entrar en la franja,
también sirven otros caminos.
