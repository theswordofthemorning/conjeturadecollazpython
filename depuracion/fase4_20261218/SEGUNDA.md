# Dos imitaciones y un relevo

[Escena](PILOTO.md) · [Tandas F4-01 a F4-20](tandas.json) · [Descuento sobre la criba anterior](DESCUENTO.md)

Se trabaja con \(n>1\) entero, \(T(x)=x/2\) si es par y
\(T(x)=(3x+1)/2\) si es impar. Los relojes cuentan aplicaciones de
\(T\) desde cero y continúan al pasar por 1. Una reunión permite
índices distintos. Es una relación transitiva, pues se pueden
prolongar las dos coincidencias hasta el mismo punto del camino
intermedio. Es suficiente encontrar una reunión con un positivo menor
para descartar a \(n\) como mínimo de su componente.

## Dos relojes sincronizados

Entre \(n\equiv3\bmod4\), copiar a −5 al menos cuatro pasos desde
\(T^3 n\) equivale a estar en una de las dos filas siguientes. Escribir
\(U=T^3n,\ V=T^7(n-1)\).

| \(n\) | \(D\) | \(c\) | \(U+5\) | \(V+1\) | Padres con ese resto |
| --- | --- | ---: | --- | --- | ---: |
| \(31+128i\) | \(7+27i\) | 1 | \(16D\) | \(3D\) | 1030 |
| \(123+128i\) | \(9+9i\) | 2 | \(16D\) | \(9D\) | 280 |

Con \(D=2^h q\), \(q\) impar, se copian \(4+h\) y \(h\) pasos
respectivamente. Ambos discrepan por primera vez en la lectura del
sitio \(7+h\). Para \(h=0\) la segunda imitación dura cero pasos.
En \(n=r+589824t\), el incremento de \(D\) por unidad de \(t\) es
\(2^9\) por un impar. Si \(h<9\) queda fijo. Los diez restos con
\(h\ge9\) en la base admiten longitudes arbitrarias.

Sea \(-g=T^{4+h}(-5)\). Multiplicar la separación de los dos
recorridos por 3 en cada impar y dividir por 2 en cada paso da
\[
T^{7+h}n+g=3^{4+h-\lfloor(4+h)/3\rfloor}q,\qquad
T^{7+h}(n-1)+1=3^{h+c}q.
\]
[SalidasJuntas](lean/SalidasJuntas.lean) prueba la clasificación,
el instante de salida y las dos fórmulas para todo parámetro.
El [censo doble](evidencia/03.txt) cuenta los restos, incluidas
las 270 casas de duración cero. Las entradas que prolongarían la
primera copia indefinidamente obligan a \(D=0\) en los enteros
2-ádicos y dan −59/27 y −5. En positivos siempre se sale.

## Segunda imitación

Los cinco padres de la lista con salida exacta en 15 son
\(15775,146847,212383,343455,540063\). Trabajar en toda la clase
\(n\equiv15775\bmod65536\) da, con \(X=T^{16}n\),

\[
65536X=177147n+223259,\qquad T^{16}(n-1)=3X+7.
\]

Para \(k,b\ge0\) se elige la salida
\[
9X+50=8^{k+1}(8b+2). \tag{1}
\]
Es la condición `Vuelta` de [SegundaVuelta](lean/SegundaVuelta.lean).
La progresión de cada uno de los cinco padres tiene
\(X=X_0+3^{13}t\). Por tanto (1) fija exactamente un resto de \(t\)
módulo \(8^{k+2}\), por inversión de \(3^{15}\). El cociente
es positivo y congruente a 2 módulo 8. Dos valores de \(k\) son
incompatibles porque dan distintas valoraciones en dos. En el piloto,
los primeros restos de \(t\) son 19, 291, 2467 y 3491.

La condición fuerza \(X\equiv6\bmod8\). Tres pasos más dan
\(x=T^{19}n\), \(y=T^{19}(n-1)=3x+5\) y
\(x+5=8^k(8b+2)\). Se leen \(k\) vueltas de 110 en \(x\) y 011
en \(y\). Cada vuelta multiplica \(x+5\) e \(y+10\) por \(9/8\),
el mismo movimiento de [Final de vecinas](../zorro20261213/FINAL_VECINAS.md)
con hipótesis distintas aquí.

Poner \(u=4b+1\) y \(4a+5=9^ku\). Justo antes de salir, los dos
sitios son \(8a+5,24a+20\). Tres pasos 100 y 001 dejan, para
\(J=22+3k\),

\[
T^Jn=3a+2,\qquad T^J(n-1)=9a+8 .
\]

### Cuándo sirve el tercer participante

El entero \(a\) es positivo. La relación que decide su precio es
\[
 8^k\,524288(8a+10)=9^k(1594323n+5286131).
\]
El cociente \((9/8)^k\) crece. Sustituir 8 y 9 vueltas en la
comparación con \(n\ge15775\) da \(a<n\) hasta ocho inclusive
y \(n<a\) desde nueve. En Lean son `hasta` y `desde`.

Escribir \(a+1=2^s q\) con \(q\) impar. Definir \(D_+(a)\) por
\(3^s q\equiv1\bmod4\). Al sumar uno a los tres sitios
\(a,3a+2,9a+8\), se obtienen \(A,3A,9A\), con \(A=a+1\).
Después de \(s\) impares, \(A\) se sustituye por \(3^s q\).
En dos pasos más el centro coincide con la derecha si \(D_+(a)\)
y con la izquierda en otro caso, por [Cimas.alterna](../zorro20261213/TresCimas.lean).

Hasta ocho vueltas los dos posibles orígenes \(a\) y \(n-1\) son
menores. Así quedan cubiertas **nueve progresiones completas por padre**.
Para \(t=211\) en 212383, \(k=0\) y \(a=47387283\).
El orden de \(a+1\) en dos es 2 y la pareja inicial se reúne en 26.
En cada progresión \(a\) avanza de \(3^{15+2k}\) en \(3^{15+2k}\).
Se pueden imponer órdenes \(s\) arbitrariamente grandes, de modo que
esta construcción no requiere un plazo uniforme.

## Relevo para cualquier k desde nueve

La [prueba Lean](lean/Relevo.lean) usa la misma salida y dos
observaciones adicionales.

1. De (1), \(8^ku=(9X+50)/16<2n\). El origen
   \(m=4^ku-1\) es positivo menor que \(n\). Al cabo de \(2k\)
   impares llega a \(9^ku-1=4(a+1)\). Dos mitades lo llevan
   a \(a+1\). **Cualquier** reunión de \(a\) con \(a+1\)
   proporciona una reunión con menor si el centro elige la izquierda.
2. El origen \(p=8^ku-5\) llega en \(3k\) pasos a \(4a\).
   Si \(a\equiv1\bmod16\), entonces \(9^{k-1}u\equiv1\bmod64\).
   [Tres Cimas](../zorro20261213/TRES_CIMAS.md) aporta un visitante
   con \(8m<p<2n\), que se reúne con \(a\).

Las tres reglas suficientes de `tresReglas` son disjuntas.

| Condición | Testigo | Densidad en (1) a k fijo |
| --- | --- | ---: |
| \(D_+(a)\) | \(n-1\) | \(1/2\) |
| \(a=4v+2,\ D_+(v)\) | \(4^ku-1\) | \(1/8\) |
| \(a\equiv1\bmod16\) | Visitante de Tres Cimas | \(1/16\) |

En la segunda fila \(T^2a=3v+2,\ T^2(a+1)=9v+8\).
En ella \(a+1\equiv3\bmod4\). En la tercera \(s=1\) y
\(q\equiv1\bmod8\). Por tanto ambas excluyen la primera.

**Cuenta escrita.** En una progresión de paso impar, para cada
\(s\ge0\), fijar \(v_2(a+1)=s\) y el residuo de \(q\) admisible
módulo 4 pesa \(2^{-s-2}\). La cola de órdenes a partir de \(S\)
pesa \(2^{-S}\). Así la primera fila pesa \(1/2\), y la segunda
\(1/4\) por \(1/2\), pues en su progresión \(v\) también avanza
con paso impar. La tercera pesa \(1/16\). En total se cubre al menos
**\(11/16\)** en cada salida de (1) con \(k\ge9\).

Dentro de cada casa, la unión de (1) para todos los \(k\) pesa
\(\sum_{k\ge0}8^{-k-2}=1/56\). Los \(k\ge K\) están en un solo
resto módulo \(8^{K+1}\), lo que justifica pasar a la unión infinita.
Las reglas dejan en esta unión una masa relativa a la casa de
\(5/(16\cdot56\cdot8^9)\). Esta cuenta **bruta** deja fuera las
demás salidas y puede contener reuniones ya conocidas. La [ganancia
neta](DESCUENTO.md) se calcula por separado para \(k\le8\).
